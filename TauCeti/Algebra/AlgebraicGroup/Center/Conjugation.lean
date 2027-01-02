/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.Center.Functoriality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FaithfullyFlatPoints
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.Algebra.AlgebraicGroup.FaithfullyFlatDescent
import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Basic
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# The conjugation action of a central quotient

Let `p : G → Q` be a faithfully flat homomorphism of affine groups over a commutative ring `R` with
central kernel. Conjugation by a point `a` of `G` depends only on `p(a)`, so `Q` acts on `G` by
automorphisms. A point `x` of `Q` over a value algebra `B` need not lift to `G(B)`. It lifts over a
faithfully flat extension of `B`, and conjugation by the lift descends to `G_B`, because two lifts
differ by a central point. This gives homomorphisms `Q(B) → Aut G(B)`, natural in `B`, and
`Q(R) → Aut G`. The composite of the second one with `G(R) → Q(R)` is the action of `G(R)` by inner
automorphisms.

The main case is the adjoint group `G/Z(G)` of an affine group of finite type over a field `k`. Its
group of rational points acts faithfully on `G`, and it can be larger than the group of inner
automorphisms of points of `G(k)`. For `SL₂` the quotient of these groups is `kˣ/(kˣ)²`.

In coordinates `p` is the morphism `f : H ⟶ K`, with `G = Spec K` and `Q = Spec H`.

## Main declarations

* `TauCeti.CommHopfAlgCat.centralQuotientConjugationAlgHom`: the map `K → H ⊗ K` which is the
  action `Q × G → G` in coordinates.
* `TauCeti.CommHopfAlgCat.centralQuotientConj`: the action of `Q(B)` on `G(B)`. It is computed by
  lifts (`TauCeti.CommHopfAlgCat.mapValue_centralQuotientConj_of_mapDomain_eq`) and it is natural
  in `B` and in the affine group. It is compatible with extension of the base ring
  (`TauCeti.CommHopfAlgCat.centralQuotientConj_baseChangePointsMulEquiv`).
* `TauCeti.CommHopfAlgCat.centralQuotientAut`: the action of `Q(R)` by automorphisms of `G`, with
  `TauCeti.CommHopfAlgCat.pointsAction_centralQuotientAut` for its effect on points. After a base
  change over which a point of `Q` lifts, it is inner
  (`TauCeti.CommHopfAlgCat.baseChangeAction_centralQuotientAut`). It is natural under isomorphisms
  (`TauCeti.CommHopfAlgCat.conjAut_centralQuotientAut`).
* `CommHopfAlgCat.centerQuotientAut`: the action of the rational points of the
  adjoint group. It is faithful
  (`CommHopfAlgCat.centerQuotientAut_injective`), and its range is normal in
  `Aut G`.
* `TauCeti.CommHopfAlgCat.innerConjugationIso_eq_iff_mapDomain_eq` and its case
  `TauCeti.FiniteTypeCommHopfAlgCat.innerConjugationIso_eq_iff_mapDomain_eq`: two points of `G`
  conjugate in the same way exactly when they agree in the adjoint group.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §3.3 and §7.1.
* J. S. Milne, *Algebraic Groups* (2017), §§5.c and 21.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u u' v w w'

section Points

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R} {f : H ⟶ K}
  (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat) (hker : (kernelHopfIdeal f).IsCentral)

include hker in
/-- Two points with the same image in the quotient by a central subgroup conjugate in the same
way. -/
theorem conj_eq_conj_of_mapDomain_eq {B : Type w} [CommRing B] [Algebra R B]
    {a b : WithConv (K →ₐ[R] B)} (hab : BialgHom.mapDomain f.hom a = BialgHom.mapDomain f.hom b)
    (g : WithConv (K →ₐ[R] B)) : a * g * a⁻¹ = b * g * b⁻¹ := by
  have hc := (isCentralPoint_of_mapDomain_eq_one hker (g := b⁻¹ * a)
    (by rw [map_mul, map_inv, hab, inv_mul_cancel])).commute g
  calc a * g * a⁻¹ = b * ((b⁻¹ * a) * g) * a⁻¹ := by group
    _ = b * g * b⁻¹ := by rw [hc.eq]; group

include hf in
private theorem faithfullyFlat_map :
    (Algebra.TensorProduct.map f.hom.toAlgHom (AlgHom.id R K)).toRingHom.FaithfullyFlat :=
  RingHom.FaithfullyFlat.tensorProductMap hf (.of_bijective Function.bijective_id)

include hf hker in
private theorem exists_coaction : ∃ c : K →ₐ[R] H ⊗[R] K,
    (Algebra.TensorProduct.map f.hom.toAlgHom (AlgHom.id R K)).comp c =
      HopfAlgebra.conjugationAlgHom := by
  let i : H ⊗[R] K →ₐ[R] K ⊗[R] K :=
    Algebra.TensorProduct.map f.hom.toAlgHom (AlgHom.id R K)
  have hi : i.toRingHom.FaithfullyFlat := faithfullyFlat_map hf
  obtain ⟨c, hc⟩ := AlgHom.exists_mapValue_eq_of_forall_comp_eq hi
    (f := toConv (HopfAlgebra.conjugationAlgHom (R := R) (H := K))) fun C _ _ l r hlr ↦ by
      have h₁ := congrArg (·.comp Algebra.TensorProduct.includeLeft) hlr
      have h₂ := congrArg (·.comp Algebra.TensorProduct.includeRight) hlr
      simp only [i, AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
        Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id] at h₁ h₂
      rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv,
        HopfAlgebra.comp_conjugationAlgHom, HopfAlgebra.comp_conjugationAlgHom, toConv_ofConv,
        toConv_ofConv, h₂]
      refine conj_eq_conj_of_mapDomain_eq hker ?_ _
      rw [BialgHom.mapDomain_apply, BialgHom.mapDomain_apply]
      exact congrArg toConv h₁
  exact ⟨c.ofConv, toConv_injective ((AlgHom.mapValue_apply i c).symm.trans hc)⟩

/-- **The conjugation action of a central quotient, in coordinates.** For a faithfully flat
homomorphism `G → Q` with central kernel, given by `f : H ⟶ K`, this is the map `K → H ⊗ K` of the
action `Q × G → G`. It is the factorization of `TauCeti.HopfAlgebra.conjugationAlgHom` through
`f ⊗ id`, see `TauCeti.CommHopfAlgCat.map_comp_centralQuotientConjugationAlgHom`. -/
noncomputable def centralQuotientConjugationAlgHom : K →ₐ[R] H ⊗[R] K :=
  (exists_coaction hf hker).choose

/-- The action of the quotient, pulled back along `G × G → Q × G`, is the conjugation of `G`. -/
theorem map_comp_centralQuotientConjugationAlgHom :
    (Algebra.TensorProduct.map f.hom.toAlgHom (AlgHom.id R K)).comp
      (centralQuotientConjugationAlgHom hf hker) = HopfAlgebra.conjugationAlgHom :=
  (exists_coaction hf hker).choose_spec

/-- The map `K → H ⊗ K` of the action of the quotient is the only factorization of the conjugation
of `G` through `f ⊗ id`. -/
theorem eq_centralQuotientConjugationAlgHom_iff {c : K →ₐ[R] H ⊗[R] K} :
    c = centralQuotientConjugationAlgHom hf hker ↔
      (Algebra.TensorProduct.map f.hom.toAlgHom (AlgHom.id R K)).comp c =
        HopfAlgebra.conjugationAlgHom := by
  rw [← map_comp_centralQuotientConjugationAlgHom hf hker]
  exact (AlgHom.cancel_left (faithfullyFlat_map hf).injective).symm

section Action

variable {B : Type w} [CommRing B] [Algebra R B]

private noncomputable def conj (x : WithConv (H →ₐ[R] B)) (g : WithConv (K →ₐ[R] B)) :
    WithConv (K →ₐ[R] B) :=
  toConv ((Algebra.TensorProduct.productMap x.ofConv g.ofConv).comp
    (centralQuotientConjugationAlgHom hf hker))

private theorem conj_mapDomain (a g : WithConv (K →ₐ[R] B)) :
    conj hf hker (BialgHom.mapDomain f.hom a) g = a * g * a⁻¹ := by
  apply ofConv_injective
  rw [conj, ofConv_toConv, ← HopfAlgebra.productMap_comp_conjugationAlgHom,
    ← map_comp_centralQuotientConjugationAlgHom hf hker, ← AlgHom.comp_assoc]
  congr 1
  ext <;> simp

private theorem mapValue_conj {C : Type w'} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (x : WithConv (H →ₐ[R] B)) (g : WithConv (K →ₐ[R] B)) :
    AlgHom.mapValue φ (conj hf hker x g) =
      conj hf hker (AlgHom.mapValue φ x) (AlgHom.mapValue φ g) := by
  apply ofConv_injective
  simp only [conj, AlgHom.mapValue_apply, ofConv_toConv, ← AlgHom.comp_assoc]
  congr 1
  ext <;> simp

private theorem mapValue_conj_of_mapDomain_eq {C : Type w'} [CommRing C] [Algebra R C]
    {φ : B →ₐ[R] C} {x : WithConv (H →ₐ[R] B)} {a : WithConv (K →ₐ[R] C)}
    (ha : BialgHom.mapDomain f.hom a = AlgHom.mapValue φ x) (g : WithConv (K →ₐ[R] B)) :
    AlgHom.mapValue φ (conj hf hker x g) = a * AlgHom.mapValue φ g * a⁻¹ := by
  rw [mapValue_conj, ← ha, conj_mapDomain]

private theorem conj_one (g : WithConv (K →ₐ[R] B)) : conj hf hker 1 g = g := by
  rw [← map_one (BialgHom.mapDomain f.hom), conj_mapDomain, one_mul, inv_one, mul_one]

private theorem conj_mul (x y : WithConv (H →ₐ[R] B)) (g : WithConv (K →ₐ[R] B)) :
    conj hf hker (x * y) g = conj hf hker x (conj hf hker y g) := by
  obtain ⟨C, _, _, i, a, b, hi, ha, hb⟩ :=
    exists_faithfullyFlat_mapDomain_eq_mapValue_and f hf x y
  apply AlgHom.mapValue_injective hi.injective
  rw [mapValue_conj_of_mapDomain_eq hf hker (a := a * b) (by rw [map_mul, map_mul, ha, hb]),
    mapValue_conj_of_mapDomain_eq hf hker ha, mapValue_conj_of_mapDomain_eq hf hker hb]
  group

private theorem conj_mul_right (x : WithConv (H →ₐ[R] B)) (g h : WithConv (K →ₐ[R] B)) :
    conj hf hker x (g * h) = conj hf hker x g * conj hf hker x h := by
  obtain ⟨C, _, _, i, a, hi, ha⟩ := exists_faithfullyFlat_mapDomain_eq_mapValue f hf x
  apply AlgHom.mapValue_injective hi.injective
  simp only [map_mul, mapValue_conj_of_mapDomain_eq hf hker ha]
  group

variable (B) in
/-- **The conjugation action of a central quotient on points.** For a faithfully flat homomorphism
`G → Q` with central kernel, a point of `Q` over `B` acts on the group `G(B)`, although it need not
lift to `G(B)`. The image of `a ∈ G(B)` acts by conjugation with `a`, see
`TauCeti.CommHopfAlgCat.centralQuotientConj_mapDomain`. -/
noncomputable def centralQuotientConj :
    WithConv (H →ₐ[R] B) →* MulAut (WithConv (K →ₐ[R] B)) where
  toFun x :=
    { toFun := conj hf hker x
      invFun := conj hf hker x⁻¹
      left_inv g := by rw [← conj_mul, inv_mul_cancel, conj_one]
      right_inv g := by rw [← conj_mul, mul_inv_cancel, conj_one]
      map_mul' := conj_mul_right hf hker x }
  map_one' := MulEquiv.ext (conj_one hf hker)
  map_mul' x y := MulEquiv.ext (conj_mul hf hker x y)

/-- The action on points is the evaluation of the coordinate form of the action. -/
theorem ofConv_centralQuotientConj (x : WithConv (H →ₐ[R] B)) (g : WithConv (K →ₐ[R] B)) :
    (centralQuotientConj hf hker B x g).ofConv =
      (Algebra.TensorProduct.productMap x.ofConv g.ofConv).comp
        (centralQuotientConjugationAlgHom hf hker) :=
  (rfl)

/-- The image in `Q` of a point `a` of `G` acts by conjugation with `a`.The attribute is
`simp↓` so that `simp` applies it before it unfolds `BialgHom.mapDomain`. -/
@[simp↓]
theorem centralQuotientConj_mapDomain (a : WithConv (K →ₐ[R] B)) :
    centralQuotientConj hf hker B (BialgHom.mapDomain f.hom a) = MulAut.conj a :=
  MulEquiv.ext (conj_mapDomain hf hker a)

/-- The action on points is natural in the value algebra. -/
theorem mapValue_centralQuotientConj {C : Type w'} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (x : WithConv (H →ₐ[R] B)) (g : WithConv (K →ₐ[R] B)) :
    AlgHom.mapValue φ (centralQuotientConj hf hker B x g) =
      centralQuotientConj hf hker C (AlgHom.mapValue φ x) (AlgHom.mapValue φ g) :=
  mapValue_conj hf hker φ x g

/-- **The action on points is conjugation by a lift.** Let `a` be a lift of the point `x` of `Q`
over an extension `C` of the value algebra `B`. Then over `C` the action of `x` is conjugation with
`a`. -/
theorem mapValue_centralQuotientConj_of_mapDomain_eq {C : Type w'} [CommRing C] [Algebra R C]
    {φ : B →ₐ[R] C} {x : WithConv (H →ₐ[R] B)} {a : WithConv (K →ₐ[R] C)}
    (ha : BialgHom.mapDomain f.hom a = AlgHom.mapValue φ x) (g : WithConv (K →ₐ[R] B)) :
    AlgHom.mapValue φ (centralQuotientConj hf hker B x g) = a * AlgHom.mapValue φ g * a⁻¹ :=
  mapValue_conj_of_mapDomain_eq hf hker ha g

/-- On `Q` the action of `x` induces conjugation with `x`. -/
@[simp↓]
theorem mapDomain_centralQuotientConj (x : WithConv (H →ₐ[R] B)) (g : WithConv (K →ₐ[R] B)) :
    BialgHom.mapDomain f.hom (centralQuotientConj hf hker B x g) =
      x * BialgHom.mapDomain f.hom g * x⁻¹ := by
  obtain ⟨C, _, _, i, a, hi, ha⟩ := exists_faithfullyFlat_mapDomain_eq_mapValue f hf x
  apply AlgHom.mapValue_injective hi.injective
  rw [← BialgHom.mapDomain_mapValue_apply, mapValue_centralQuotientConj_of_mapDomain_eq hf hker ha]
  simp only [map_mul, map_inv, ha, BialgHom.mapDomain_mapValue_apply]

/-- **The action on points is natural in the affine group**: for a commutative square of affine
groups `G → G'` and `Q → Q'`, the homomorphism `G(B) → G'(B)` is equivariant along
`Q(B) → Q'(B)`. -/
theorem mapDomain_hom_centralQuotientConj {H' K' : _root_.CommHopfAlgCat.{v} R} {f' : H' ⟶ K'}
    (hf' : f'.hom.toAlgHom.toRingHom.FaithfullyFlat) (hker' : (kernelHopfIdeal f').IsCentral)
    {σ : K' ⟶ K} {τ : H' ⟶ H} (h : f' ≫ σ = τ ≫ f) (x : WithConv (H →ₐ[R] B))
    (g : WithConv (K →ₐ[R] B)) :
    BialgHom.mapDomain σ.hom (centralQuotientConj hf hker B x g) =
      centralQuotientConj hf' hker' B (BialgHom.mapDomain τ.hom x)
        (BialgHom.mapDomain σ.hom g) := by
  obtain ⟨C, _, _, i, a, hi, ha⟩ := exists_faithfullyFlat_mapDomain_eq_mapValue f hf x
  have ha' : BialgHom.mapDomain f'.hom (BialgHom.mapDomain σ.hom a) =
      AlgHom.mapValue i (BialgHom.mapDomain τ.hom x) := by
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, h,
      _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply, ha,
      BialgHom.mapDomain_mapValue_apply]
  apply AlgHom.mapValue_injective hi.injective
  rw [mapValue_centralQuotientConj_of_mapDomain_eq hf' hker' ha',
    ← BialgHom.mapDomain_mapValue_apply, mapValue_centralQuotientConj_of_mapDomain_eq hf hker ha,
    map_mul, map_mul, map_inv, BialgHom.mapDomain_mapValue_apply]

end Action

/-- **The action on points is compatible with extension of the base ring.** Let `S` be an extension
of `R`. For points with values in an `S`-algebra `B`, the action of `Q_S` on `G_S` is the action of
`Q` on `G`. -/
theorem centralQuotientConj_baseChangePointsMulEquiv {S : Type u'} [CommRing S] [Algebra R S]
    (hf' : (baseChangeMap (K := S) f).hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hker' : (kernelHopfIdeal (baseChangeMap (K := S) f)).IsCentral) {B : Type w} [CommRing B]
    [Algebra R B] [Algebra S B] [IsScalarTower R S B] (x : WithConv (H →ₐ[R] B))
    (g : WithConv (K →ₐ[R] B)) :
    centralQuotientConj hf' hker' B (AlgHom.baseChangePointsMulEquiv x)
        (AlgHom.baseChangePointsMulEquiv g) =
      AlgHom.baseChangePointsMulEquiv (centralQuotientConj hf hker B x g) := by
  obtain ⟨C, _, _, i, a, hi, ha⟩ := exists_faithfullyFlat_mapDomain_eq_mapValue f hf x
  let _ : Algebra S C := (i.toRingHom.comp (algebraMap S B)).toAlgebra
  have : IsScalarTower R S C := .of_algebraMap_eq fun r ↦ by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    exact (i.commutes r).symm
  let j : B →ₐ[S] C := { i.toRingHom with commutes' := fun _ ↦ rfl }
  have hji : j.restrictScalars R = i := AlgHom.ext fun _ ↦ rfl
  have hj (A : _root_.CommHopfAlgCat.{v} R) (y : WithConv (A →ₐ[R] B)) :
      AlgHom.mapValue j (AlgHom.baseChangePointsMulEquiv (K := S) y) =
        AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue i y) := by
    rw [AlgHom.mapValue_baseChangePointsMulEquiv, hji]
  apply AlgHom.mapValue_injective (φ := j) hi.injective
  rw [hj, mapValue_centralQuotientConj_of_mapDomain_eq hf hker ha,
    mapValue_centralQuotientConj_of_mapDomain_eq hf' hker'
      (a := AlgHom.baseChangePointsMulEquiv a) (by
        rw [hj, ← ha, hom_baseChangeMap, BialgHom.baseChangePointsMulEquiv_mapDomain]), hj,
    map_mul, map_mul, map_inv]

end Points

section Aut

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{u} R} {f : H ⟶ K}
  (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat) (hker : (kernelHopfIdeal f).IsCentral)

private theorem centralQuotientConj_naturality (x : WithConv (H →ₐ[R] R)) {A : Type v} {B : Type w}
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    {g h : WithConv (K →ₐ[R] A)}
    (hgh : centralQuotientConj hf hker A (AlgHom.mapValue (Algebra.ofId R A) x) g = h) :
    centralQuotientConj hf hker B (AlgHom.mapValue (Algebra.ofId R B) x) (AlgHom.mapValue φ g) =
      AlgHom.mapValue φ h := by
  rw [← hgh, mapValue_centralQuotientConj, AlgHom.mapValue_mapValue_ofId]

private noncomputable def conjIso (x : WithConv (H →ₐ[R] R)) : K ≅ K :=
  isoOfPoints (fun A : CommAlgCat.{u} R ↦ WithConv (K →ₐ[R] A))
    (fun A ↦ centralQuotientConj hf hker A (AlgHom.mapValue (Algebra.ofId R A) x))
    (fun _ ↦ MulEquiv.refl _) fun φ _ _ ↦ centralQuotientConj_naturality hf hker x φ.hom

private theorem mapDomain_conjIso {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (H →ₐ[R] R)) (g : WithConv (K →ₐ[R] A)) :
    BialgHom.mapDomain (conjIso hf hker x).hom.hom g =
      centralQuotientConj hf hker A (AlgHom.mapValue (Algebra.ofId R A) x) g := by
  rw [BialgHom.mapDomain_apply]
  exact apply_comp_isoOfPoints_hom (fun A : CommAlgCat.{u} R ↦ WithConv (K →ₐ[R] A))
    (fun A ↦ centralQuotientConj hf hker A (AlgHom.mapValue (Algebra.ofId R A) x))
    (fun _ ↦ MulEquiv.refl _) (fun φ _ _ ↦ centralQuotientConj_naturality hf hker x φ.hom)
    (A := CommAlgCat.of R A)
    (centralQuotientConj hf hker A (AlgHom.mapValue (Algebra.ofId R A) x)) id
    (fun B φ _ _ ↦ centralQuotientConj_naturality hf hker x φ) g

/-- **The action of a central quotient by automorphisms.** For a faithfully flat homomorphism
`G → Q` of affine groups over `R` with central kernel, the group `Q(R)` acts on `G`. On points the
action is `TauCeti.CommHopfAlgCat.centralQuotientConj`, see
`TauCeti.CommHopfAlgCat.pointsAction_centralQuotientAut`. -/
noncomputable def centralQuotientAut : WithConv (H →ₐ[R] R) →* Aut K where
  toFun x := .of (conjIso hf hker x⁻¹)
  map_one' := aut_ext_of_mapDomain fun A _ _ g ↦ by
    refine (mapDomain_conjIso hf hker _ g).trans ?_
    rw [inv_one, map_one, map_one, MulAut.one_apply, Aut.one_asIso, Iso.refl_hom,
      hom_id_eq_bialgHom_id, BialgHom.mapDomain_id, MonoidHom.id_apply]
  map_mul' x y := aut_ext_of_mapDomain fun A _ _ g ↦ by
    refine (mapDomain_conjIso hf hker _ g).trans ?_
    rw [Aut.mul_asIso, Iso.trans_hom, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply, mul_inv_rev, map_mul, map_mul, MulAut.mul_apply,
      ← mapDomain_conjIso hf hker x⁻¹, ← mapDomain_conjIso hf hker y⁻¹]

/-- The coordinate automorphism of `x` acts on points as `x⁻¹`. The action on points which is
covariant in `x` is `TauCeti.CommHopfAlgCat.pointsAction_centralQuotientAut`. -/
theorem mapDomain_centralQuotientAut {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (H →ₐ[R] R)) (g : WithConv (K →ₐ[R] A)) :
    BialgHom.mapDomain (centralQuotientAut hf hker x).asIso.hom.hom g =
      centralQuotientConj hf hker A (AlgHom.mapValue (Algebra.ofId R A) x⁻¹) g :=
  mapDomain_conjIso hf hker x⁻¹ g

/-- On points over `A`, a point `x` of `Q(R)` acts as its image in `Q(A)`. -/
@[simp]
theorem pointsAction_centralQuotientAut (A : Type w) [CommRing A] [Algebra R A]
    (x : WithConv (H →ₐ[R] R)) :
    pointsAction (centralQuotientAut hf hker) A x =
      centralQuotientConj hf hker A (AlgHom.mapValue (Algebra.ofId R A) x) :=
  MulEquiv.ext fun g ↦ by
    rw [pointsAction_apply, ← map_inv, mapDomain_centralQuotientAut, inv_inv]

/-- **The action of a central quotient becomes inner where the point lifts.** Let a point `a` of `G`
over an extension `S` of the base ring have the same image in `Q(S)` as `x ∈ Q(R)`. Then the base
change to `S` of the automorphism given by `x` is the inner automorphism of `a`. -/
theorem baseChangeAction_centralQuotientAut {S : Type u} [CommRing S] [Algebra R S]
    {x : WithConv (H →ₐ[R] R)} {a : WithConv (K →ₐ[R] S)}
    (ha : BialgHom.mapDomain f.hom a = AlgHom.mapValue (Algebra.ofId R S) x) :
    baseChangeAction S (centralQuotientAut hf hker) x =
      (baseChange (K := S) K).innerAut (AlgHom.baseChangePointsMulEquiv a) := by
  refine inv_injective (aut_ext_of_mapDomain fun A _ _ g ↦ ?_)
  let _ : Algebra R A := Algebra.compHom A (algebraMap R S)
  have : IsScalarTower R S A := .of_algebraMap_eq' rfl
  obtain ⟨g, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).surjective g
  have hx : AlgHom.mapValue (Algebra.ofId R A) x =
      BialgHom.mapDomain f.hom (AlgHom.mapValue ((Algebra.ofId S A).restrictScalars R) a) := by
    rw [BialgHom.mapDomain_mapValue_apply, ha, AlgHom.mapValue_mapValue_ofId]
  have hc : BialgHom.mapDomain (centralQuotientAut hf hker x⁻¹).asIso.hom.hom g =
      MulAut.conj (AlgHom.mapValue ((Algebra.ofId S A).restrictScalars R) a) g := by
    rw [mapDomain_centralQuotientAut, inv_inv, hx, centralQuotientConj_mapDomain]
  have hinn : BialgHom.mapDomain ((baseChange (K := S) K).innerAut
      (AlgHom.baseChangePointsMulEquiv a))⁻¹.asIso.hom.hom (AlgHom.baseChangePointsMulEquiv g) =
      AlgHom.baseChangePointsMulEquiv
        (MulAut.conj (AlgHom.mapValue ((Algebra.ofId S A).restrictScalars R) a) g) := by
    rw [← pointsAction_apply, pointsAction_innerAut, AlgHom.mapValue_baseChangePointsMulEquiv,
      MulAut.conj_apply, map_mul, map_mul, map_inv]
  rw [hinn, ← hc, BialgHom.baseChangePointsMulEquiv_mapDomain, ← map_inv,
    baseChangeAction_asIso_hom, hom_baseChangeMap]

/-- The image in `Q(R)` of a point `a` of `G(R)` acts as the inner automorphism of `a`. -/
@[simp↓]
theorem centralQuotientAut_mapDomain (a : WithConv (K →ₐ[R] R)) :
    centralQuotientAut hf hker (BialgHom.mapDomain f.hom a) = K.innerAut a :=
  inv_injective <| aut_ext_of_mapDomain fun A _ _ g ↦ by
    rw [← pointsAction_apply, ← pointsAction_apply, pointsAction_centralQuotientAut,
      ← BialgHom.mapDomain_mapValue_apply, centralQuotientConj_mapDomain, pointsAction_innerAut,
      MulAut.conj_apply]

/-- **The action of the quotient by the whole center is faithful**: if the kernel of `G → Q`
contains all central points of `G`, then only the trivial point of `Q(R)` acts trivially. -/
theorem centralQuotientAut_injective
    (hcenter : ∀ {A : Type u} [CommRing A] [Algebra R A] {a : WithConv (K →ₐ[R] A)},
      HopfAlgebra.IsCentralPoint a → BialgHom.mapDomain f.hom a = 1) :
    Function.Injective (centralQuotientAut hf hker) := by
  refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
  obtain ⟨C, _, _, i, a, hi, ha⟩ := exists_faithfullyFlat_mapDomain_eq_mapValue f hf x
  apply AlgHom.mapValue_injective hi.injective
  rw [← ha, map_one]
  refine hcenter ((HopfAlgebra.isCentralPoint_def a).mpr fun B _ _ φ g ↦ ?_)
  have h : pointsAction (centralQuotientAut hf hker) B x g = g := by
    rw [MonoidHom.mem_ker.1 (ker_le_ker_pointsAction _ B hx), MulAut.one_apply]
  rw [pointsAction_centralQuotientAut, ← Subsingleton.elim (φ.comp i) (Algebra.ofId R B),
    ← AlgHom.mapValue_mapValue, ← ha, ← BialgHom.mapDomain_mapValue_apply,
    centralQuotientConj_mapDomain, MulAut.conj_apply] at h
  exact mul_inv_eq_iff_eq_mul.mp h

/-- **The action of a central quotient is natural under isomorphisms.** Let `e` and `τ` be the
coordinate maps of an isomorphism `G' ≅ G` and of a compatible homomorphism `Q → Q'` of central
quotients. Conjugation with the isomorphism carries the automorphism of `G` given by a point of `Q`
to the automorphism of `G'` given by its image in `Q'`. -/
theorem conjAut_centralQuotientAut {H' K' : _root_.CommHopfAlgCat.{u} R} {f' : H' ⟶ K'}
    (hf' : f'.hom.toAlgHom.toRingHom.FaithfullyFlat) (hker' : (kernelHopfIdeal f').IsCentral)
    {e : K ≅ K'} {τ : H' ⟶ H} (h : f' ≫ e.inv = τ ≫ f) (x : WithConv (H →ₐ[R] R)) :
    e.conjAut (centralQuotientAut hf hker x) =
      centralQuotientAut hf' hker' (BialgHom.mapDomain τ.hom x) := by
  refine aut_ext_of_mapDomain fun A _ _ g ↦ ?_
  simp only [Iso.conjAut_apply, Iso.trans_hom, Iso.symm_hom, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply, mapDomain_centralQuotientAut]
  rw [mapDomain_hom_centralQuotientConj hf hker hf' hker' h, ← map_inv,
    BialgHom.mapDomain_mapValue_apply, ← MonoidHom.comp_apply (BialgHom.mapDomain e.inv.hom),
    ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, e.inv_hom_id,
    hom_id_eq_bialgHom_id, BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- If an automorphism `σ` of `G` induces the endomorphism `τ` of the quotient, then it carries the
automorphism given by the point `x ∘ τ` to the one given by `x`. -/
theorem mul_centralQuotientAut_mapDomain {σ : Aut K} {τ : H ⟶ H}
    (h : f ≫ σ.asIso.hom = τ ≫ f) (x : WithConv (H →ₐ[R] R)) :
    σ * centralQuotientAut hf hker (BialgHom.mapDomain τ.hom x) =
      centralQuotientAut hf hker x * σ := by
  rw [← conjAut_centralQuotientAut hf hker hf hker (e := σ.asIso.symm) h]
  refine Aut.ext ?_
  simp only [Aut.mul_asIso, Iso.conjAut_apply, Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id,
    Iso.trans_refl]

/-- **Two points conjugate in the same way exactly when they agree in the quotient by the center.**
The points `a` and `b` of `G` have values in an `R`-algebra `S`, and their inner automorphisms are
automorphisms of the base change of `G` to `S`. The hypothesis says that the points over `S` killed
by `G → Q` are the central ones. -/
theorem innerConjugationIso_eq_iff_mapDomain_eq {S : Type u} [CommRing S] [Algebra R S]
    (hcenter : ∀ a : WithConv (K →ₐ[R] S),
      BialgHom.mapDomain f.hom a = 1 ↔ HopfAlgebra.IsCentralPoint a)
    {a b : WithConv (K →ₐ[R] S)} :
    (baseChange (K := S) K).innerConjugationIso (AlgHom.baseChangePointsMulEquiv a) =
      (baseChange (K := S) K).innerConjugationIso (AlgHom.baseChangePointsMulEquiv b) ↔
      BialgHom.mapDomain f.hom a = BialgHom.mapDomain f.hom b := by
  let J := baseChange (K := S) K
  have hab : J.innerConjugationIso (AlgHom.baseChangePointsMulEquiv (a * b⁻¹)) = Iso.refl _ ↔
      HopfAlgebra.IsCentralPoint (a * b⁻¹) := by
    have h := HopfAlgebra.isCentralPoint_baseChangePointsMulEquiv_symm_iff
      (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (a * b⁻¹))
    rw [MulEquiv.symm_apply_apply] at h
    exact (J.innerConjugationIso_eq_refl_iff _).trans h.symm
  rw [← mul_inv_eq_one (a := BialgHom.mapDomain _ a), ← map_inv, ← map_mul, hcenter, ← hab, map_mul,
    map_inv, _root_.CommHopfAlgCat.innerConjugationIso_mul,
    _root_.CommHopfAlgCat.innerConjugationIso_inv_point]
  refine ⟨fun h ↦ by rw [h, Iso.self_symm_id], fun h ↦ ?_⟩
  simpa using congrArg (· ≪≫ J.innerConjugationIso (AlgHom.baseChangePointsMulEquiv b)) h

end Aut

end TauCeti.CommHopfAlgCat

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- **Two points conjugate in the same way exactly when they agree in the adjoint group.** This is
`TauCeti.CommHopfAlgCat.innerConjugationIso_eq_iff_mapDomain_eq` for the quotient `G/Z(G)`. -/
theorem innerConjugationIso_eq_iff_mapDomain_eq {S : Type u} [CommRing S] [Algebra k S]
    {a b : WithConv (H.obj →ₐ[k] S)} :
    (CommHopfAlgCat.baseChange (K := S) H.obj).innerConjugationIso
        (AlgHom.baseChangePointsMulEquiv a) =
      (CommHopfAlgCat.baseChange (K := S) H.obj).innerConjugationIso
        (AlgHom.baseChangePointsMulEquiv b) ↔
      BialgHom.mapDomain H.centerQuotientι.hom a = BialgHom.mapDomain H.centerQuotientι.hom b :=
  CommHopfAlgCat.innerConjugationIso_eq_iff_mapDomain_eq fun _ ↦
    H.mapDomain_centerQuotientι_eq_one_iff

end TauCeti.FiniteTypeCommHopfAlgCat

namespace CommHopfAlgCat

universe u

open TauCeti TauCeti.CommHopfAlgCat

variable {k : Type u} [Field k] (H : CommHopfAlgCat.{u} k) [Algebra.FiniteType k H]

/-- **The action of the adjoint group by automorphisms.** The rational points of `G/Z(G)` act on an
affine group `G = Spec H` of finite type over a field. A rational point of `G/Z(G)` need not lift to
a rational point of `G`, so the automorphism need not be the inner automorphism of a rational
point. -/
noncomputable abbrev centerQuotientAut :
    WithConv ((FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj →ₐ[k] k) →* Aut H :=
  centralQuotientAut (K := H) (f := (FiniteTypeCommHopfAlgCat.of k H).centerQuotientι)
    (FiniteTypeCommHopfAlgCat.of k H).faithfullyFlat_centerQuotientι
    (FiniteTypeCommHopfAlgCat.of k H).isCentral_kernelHopfIdeal_centerQuotientι

/-- The adjoint group acts faithfully. -/
theorem centerQuotientAut_injective : Function.Injective H.centerQuotientAut :=
  centralQuotientAut_injective _ _
    (FiniteTypeCommHopfAlgCat.of k H).mapDomain_centerQuotientι_eq_one_iff.mpr

/-- The inner automorphisms of rational points come from the adjoint group. -/
theorem range_innerAut_le_range_centerQuotientAut :
    H.innerAut.range ≤ H.centerQuotientAut.range := by
  rintro _ ⟨g, rfl⟩
  exact ⟨_, centralQuotientAut_mapDomain _ _ g⟩

/-- Over an algebraically closed field, the automorphisms given by the adjoint group are the inner
automorphisms of rational points. -/
theorem range_centerQuotientAut_eq [IsAlgClosed k] :
    H.centerQuotientAut.range = H.innerAut.range := by
  refine le_antisymm ?_ H.range_innerAut_le_range_centerQuotientAut
  rintro _ ⟨x, rfl⟩
  let G := FiniteTypeCommHopfAlgCat.of k H
  obtain ⟨g, rfl⟩ := mapDomain_surjective_of_injective k G.centerQuotientι
    G.faithfullyFlat_centerQuotientι.injective x
  exact ⟨g, (centralQuotientAut_mapDomain _ _ g).symm⟩

end CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]

/-- The automorphisms given by the rational points of the adjoint group form a normal subgroup. -/
instance normal_range_centerQuotientAut : H.centerQuotientAut.range.Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ σ
    have hle : kernelHopfIdeal
        ((FiniteTypeCommHopfAlgCat.of k H).centerQuotientι ≫ (σ⁻¹).asIso.hom) ≤
          centerDefiningIdeal H := by
      rw [kernelHopfIdeal_comp, FiniteTypeCommHopfAlgCat.kernelHopfIdeal_centerQuotientι_eq]
      exact map_centerDefiningIdeal_le _ (ConcreteCategory.bijective_of_isIso (σ⁻¹).asIso.hom).1
    exact ⟨_, (inv_mul_eq_iff_eq_mul.mp (mul_centralQuotientAut_mapDomain _ _
      (FiniteTypeCommHopfAlgCat.liftCenterQuotient_comp_centerQuotientι _ hle).symm x)).trans
        (mul_assoc ..).symm⟩

end TauCeti.CommHopfAlgCat
