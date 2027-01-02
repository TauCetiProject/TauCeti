/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.Coalgebra.Convolution
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Bialgebra.BaseChange

/-!
# Central points of an affine group scheme

Let `H` be a commutative bialgebra over `R`, so that `A ↦ (H →ₐ[R] A)` is the functor of points
of the affine monoid scheme `Spec H`, a group functor when `H` is a Hopf algebra. A point
`g : H →ₐ[R] A` is **central** when its image in `G(B)` commutes with *every* `B`-point of `G`,
for every `A`-algebra `B`, and not merely with the points over `A` itself.

Quantifying over all value algebras is what makes the notion correct: an element of the abstract
group `G(A)` may commute with everything in `G(A)` without commuting with the points of `G` over
larger algebras, so the naive condition does not describe a subgroup scheme. The same functorial
formulation is used for the kernel of a central isogeny in
`TauCeti.GroupScheme.HasCentralKernel`.

The main result is that a single test algebra decides the question:
`TauCeti.HopfAlgebra.isCentralPoint_iff_commute_includeRight` says that `g` is central exactly
when its image in `G(A ⊗[R] H)` commutes with the tautological point `h ↦ 1 ⊗ₜ h`. Every other
value algebra is a specialization of that universal one, because an algebra map out of
`A ⊗[R] H` is exactly a pair consisting of an `A`-algebra and a point.

Specialized to the tautological point of `G` over `H` itself, the criterion says that `G` is a
commutative group functor exactly when `H` is cocommutative
(`TauCeti.HopfAlgebra.isCentralPoint_id_iff_isCocomm`).

## Main declarations

* `TauCeti.HopfAlgebra.IsCentralPoint`: centrality of a point of the functor of points.
* `TauCeti.HopfAlgebra.center`: the central points as a subgroup of the group of points.
* `TauCeti.HopfAlgebra.instIsMulCommutativeCenter`: the central points form a commutative group.
* `TauCeti.HopfAlgebra.centralTwist`: the product of a homomorphism to the group of points with a
  homomorphism to its center.

## Main results

* `TauCeti.HopfAlgebra.isCentralPoint_iff_commute_includeRight`: **one test algebra suffices**.
* `TauCeti.HopfAlgebra.isCentralPoint_mapValue_iff`: for a flat bialgebra, centrality of a point can
  be tested after an injective map of value algebras.
  `TauCeti.HopfAlgebra.isCentralPoint_mapValue_iff_of_rTensor_injective` is the version for
  a map which stays injective after tensoring with the bialgebra.
* `TauCeti.HopfAlgebra.isCentralPoint_bialgEquiv_comp_iff`: centrality of a homomorphism is
  invariant under an isomorphism of its source.
* `TauCeti.HopfAlgebra.IsCentralPoint.commute_mapDomain`: the values of a central homomorphism
  commute with all points.
* `TauCeti.HopfAlgebra.commute_includeLeft_includeRight_iff_isCocomm`: the two tensor-factor
  points of `H` commute exactly when `H` is cocommutative.
* `TauCeti.HopfAlgebra.convMul_includeRight_includeLeft`: the convolution product of the two
  tensor-factor points in the reversed order is the flipped comultiplication.
* `TauCeti.HopfAlgebra.isCentralPoint_id_iff_isCocomm`: the tautological point is central exactly
  when `H` is cocommutative.
* `TauCeti.HopfAlgebra.isCentralPoint_iff_forall_map_comul_eq`: centrality in coordinates, as
  the agreement of `g ⊗ id` on the comultiplication and on its flip.
* `TauCeti.HopfAlgebra.IsCentralPoint.mapDomain_bialgEquiv` and
  `TauCeti.HopfAlgebra.isCentralPoint_mapDomain_bialgEquiv_iff`: centrality is invariant under a
  change of coordinate bialgebra by an equivalence.
* `TauCeti.HopfAlgebra.isCentralPoint_of_mapDomain_of_surjective`: a point of a closed subgroup is
  central if it is central in the larger group.
* `TauCeti.HopfAlgebra.isCentralPoint_of_commute_mapDomain`: centrality can be tested on a
  schematically dominant homomorphism, that is, one which is injective on coordinate rings.
* `TauCeti.HopfAlgebra.IsCentralPoint.mapDomain_of_injective`: schematically dominant homomorphisms
  carry central points with values in a flat algebra to central points.
* `TauCeti.HopfAlgebra.IsCentralPoint.comp_tensorProduct_map_of_injective`: the same for a central
  homomorphism to the base change of a group, and the base change of a dominant homomorphism.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.k and §2.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.
-/

public section

open TensorProduct WithConv

namespace TauCeti

namespace HopfAlgebra

universe u v w x

section Definition

variable {R : Type u} {H : Type v} {A : Type w}
variable [CommRing R] [Ring H] [_root_.Bialgebra R H] [CommRing A] [Algebra R A]

/-- A point `g` of `Spec H` with values in `A` is **central** when, for every `R`-algebra map
`φ : A →ₐ[R] B` into a commutative `R`-algebra, the point `φ ∘ g` commutes with every `B`-point
of `Spec H`.

Commuting with the points over `A` alone is a strictly weaker condition and does not describe a
subgroup scheme; this is why the value algebra is quantified over. The quantified value algebras
live in `Type (max v w)`, which contains the universal test algebra `A ⊗[R] H`.
`TauCeti.HopfAlgebra.isCentralPoint_iff_commute_includeRight` shows that this single value algebra
already decides centrality. -/
def IsCentralPoint (g : WithConv (H →ₐ[R] A)) : Prop :=
  ∀ ⦃B : Type (max v w)⦄ [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (h : WithConv (H →ₐ[R] B)),
    Commute (AlgHom.mapValue φ g) h

/-- Centrality, restated as the defining condition. -/
theorem isCentralPoint_def (g : WithConv (H →ₐ[R] A)) :
    IsCentralPoint g ↔
      ∀ ⦃B : Type (max v w)⦄ [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
        (h : WithConv (H →ₐ[R] B)),
        Commute (AlgHom.mapValue φ g) h :=
  Iff.rfl

/-- A central point commutes with every point over its own value algebra. -/
theorem IsCentralPoint.commute {g : WithConv (H →ₐ[R] A)} (hg : IsCentralPoint g)
    (h : WithConv (H →ₐ[R] A)) : Commute g h := by
  let e : A ≃ₐ[R] ULift.{v} A := ULift.algEquiv.symm
  have hc := hg e.toAlgHom (AlgHom.mapValue e.toAlgHom h)
  have hc' := hc.map (AlgHom.mapValue (H := H) e.symm.toAlgHom)
  have hback (x : WithConv (H →ₐ[R] A)) :
      AlgHom.mapValue (H := H) e.symm.toAlgHom (AlgHom.mapValue e.toAlgHom x) = x := by
    apply ofConv_injective
    ext a
    simp [AlgHom.mapValue_apply, e]
  simpa only [hback] using hc'

/-- A central point commutes with every point over any commutative `R`-algebra after changing the
value algebra, without restricting the universe of the target value algebra. -/
theorem IsCentralPoint.commute_mapValue {g : WithConv (H →ₐ[R] A)} (hg : IsCentralPoint g)
    {B : Type x} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (h : WithConv (H →ₐ[R] B)) :
    Commute (AlgHom.mapValue φ g) h := by
  let c : RingCon (A ⊗[R] H) :=
    ringConGen fun x y ↦ ∃ a b : A ⊗[R] H, x = a * b ∧ y = b * a
  let _ : CommRing c.Quotient :=
    { (inferInstance : Ring c.Quotient) with
      mul_comm := fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦
        Quotient.sound (RingConGen.Rel.of _ _ ⟨a, b, rfl, rfl⟩) }
  let π : A ⊗[R] H →ₐ[R] c.Quotient := c.mkₐ R
  let φ₀ : A →ₐ[R] c.Quotient := π.comp Algebra.TensorProduct.includeLeft
  let h₀ : WithConv (H →ₐ[R] c.Quotient) := toConv (π.comp Algebra.TensorProduct.includeRight)
  have hc : Commute (AlgHom.mapValue φ₀ g) h₀ := hg φ₀ h₀
  let m : A ⊗[R] H →ₐ[R] B := Algebra.TensorProduct.productMap φ h.ofConv
  have hm : c ≤ RingCon.ker m.toRingHom := RingCon.ringConGen_le.2 fun x y ⟨a, b, hx, hy⟩ ↦ by
    rw [RingCon.ker_apply, hx, hy, map_mul, map_mul, mul_comm]
  let ψ : c.Quotient →ₐ[R] B := c.liftₐ m hm
  have hφ : ψ.comp φ₀ = φ := by
    ext a
    simp [ψ, φ₀, π, m]
  have hh : AlgHom.mapValue ψ h₀ = h := by
    apply ofConv_injective
    ext a
    simp [ψ, h₀, π, m, AlgHom.mapValue_apply]
  have hc' := hc.map (AlgHom.mapValue (H := H) ψ)
  rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, hφ, hh] at hc'
  exact hc'

/-- Centrality is preserved by change of value algebra, in any universe. -/
theorem IsCentralPoint.mapValue {g : WithConv (H →ₐ[R] A)} (hg : IsCentralPoint g)
    {B : Type x} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) :
    IsCentralPoint (AlgHom.mapValue φ g) := by
  intro C _ _ ψ h
  rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp]
  exact hg.commute_mapValue (ψ.comp φ) h

/-- Composition with an isomorphism of coordinate rings `A ≃ B` does not change whether a
homomorphism `Spec A → Spec H` is central. -/
theorem isCentralPoint_bialgEquiv_comp_iff {A : Type w} {B : Type x} [CommRing A]
    [_root_.Bialgebra R A] [CommRing B] [_root_.Bialgebra R B] (e : A ≃ₐc[R] B) (π : H →ₐc[R] A) :
    IsCentralPoint (toConv (e.toBialgHom.comp π).toAlgHom) ↔
      IsCentralPoint (toConv π.toAlgHom) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    simpa only [AlgHom.mapValue_apply, ofConv_toConv, BialgHom.comp_toAlgHom] using
      h.mapValue e.toBialgHom.toAlgHom⟩
  convert h.mapValue e.symm.toBialgHom.toAlgHom using 1
  exact ofConv_injective (AlgHom.ext fun x ↦ by simp [AlgHom.mapValue_apply])

/-- **The values of a central homomorphism commute with all points.** -/
theorem IsCentralPoint.commute_mapDomain {K : Type x} [CommRing K] [_root_.Bialgebra R K]
    {f : H →ₐc[R] K} (hf : IsCentralPoint (toConv f.toAlgHom)) (x : WithConv (K →ₐ[R] A))
    (y : WithConv (H →ₐ[R] A)) : Commute (BialgHom.mapDomain f x) y := by
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, ← BialgHom.mapDomain_apply] using
    hf.commute_mapValue x.ofConv y

section CoordinateEquiv

variable {K : Type x} [Ring K] [_root_.Bialgebra R K]

/-- Precomposition by a bialgebra equivalence preserves universal centrality of points. -/
theorem IsCentralPoint.mapDomain_bialgEquiv {g : WithConv (K →ₐ[R] A)}
    (hg : IsCentralPoint g) (e : H ≃ₐc[R] K) :
    IsCentralPoint (BialgHom.mapDomain (A := A) e.toBialgHom g) := by
  intro B _ _ φ h
  let E := BialgEquiv.mapDomainMulEquiv (A := B) e
  have hc := hg.commute_mapValue φ (E.symm h)
  have hc' := hc.map E.toMonoidHom
  simp only [MulEquiv.coe_toMonoidHom] at hc'
  have hnatural :
      E (AlgHom.mapValue (H := K) φ g) =
        AlgHom.mapValue (H := H) φ (BialgHom.mapDomain (A := A) e.toBialgHom g) := by
    dsimp only [E]
    rw [BialgEquiv.mapDomainMulEquiv_apply]
    exact DFunLike.congr_fun (BialgHom.mapValue_mapDomain e.toBialgHom φ) g
  rw [hnatural, E.apply_symm_apply] at hc'
  exact hc'

/-- Precomposition by a bialgebra equivalence preserves and reflects universal centrality of
points. This is invariance of the center of the functor of points under a change of coordinate
Hopf algebra. -/
theorem isCentralPoint_mapDomain_bialgEquiv_iff (e : H ≃ₐc[R] K)
    (g : WithConv (K →ₐ[R] A)) :
    IsCentralPoint (BialgHom.mapDomain (A := A) e.toBialgHom g) ↔ IsCentralPoint g := by
  constructor
  · intro hg
    have htransport := hg.mapDomain_bialgEquiv e.symm
    rw [← BialgEquiv.mapDomainMulEquiv_apply (A := A) e,
      ← BialgEquiv.mapDomainMulEquiv_symm_apply (A := A) e,
      (BialgEquiv.mapDomainMulEquiv (A := A) e).symm_apply_apply] at htransport
    exact htransport
  · exact fun hg ↦ hg.mapDomain_bialgEquiv e

end CoordinateEquiv

/-- **Closed immersions reflect central points.** Let `f` be the surjective coordinate map of a
closed immersion `G → G'` of affine monoids over a commutative ring. A point of `G` whose image in
`G'` is central is central in `G`. -/
theorem isCentralPoint_of_mapDomain_of_surjective {K : Type x} [Ring K] [_root_.Bialgebra R K]
    {g : WithConv (K →ₐ[R] A)} {f : H →ₐc[R] K} (hf : Function.Surjective f)
    (hg : IsCentralPoint (BialgHom.mapDomain f g)) : IsCentralPoint g :=
  (isCentralPoint_def g).mpr fun _ _ _ φ h ↦
    .of_map (BialgHom.mapDomain_injective_of_surjective f hf) <| by
      rw [BialgHom.mapDomain_mapValue_apply]
      exact hg.commute_mapValue φ (BialgHom.mapDomain f h)

/-- The identity point is central. -/
theorem isCentralPoint_one : IsCentralPoint (1 : WithConv (H →ₐ[R] A)) := by
  intro B _ _ φ h
  rw [map_one]
  exact Commute.one_left h

/-- A product of central points is central. -/
theorem IsCentralPoint.mul {g g' : WithConv (H →ₐ[R] A)} (hg : IsCentralPoint g)
    (hg' : IsCentralPoint g') : IsCentralPoint (g * g') := by
  intro B _ _ φ h
  rw [map_mul]
  exact (hg φ h).mul_left (hg' φ h)

/-- Over a cocommutative bialgebra every point is central, the group functor being commutative. -/
theorem isCentralPoint_of_isCocomm [_root_.Coalgebra.IsCocomm R H]
    (g : WithConv (H →ₐ[R] A)) : IsCentralPoint g :=
  fun _ _ _ _ h ↦ Commute.all _ h

end Definition

section Group

variable {R : Type u} {H : Type v} {A : Type w}
variable [CommRing R] [Ring H] [_root_.HopfAlgebra R H] [CommRing A] [Algebra R A]

/-- The inverse of a central point is central. -/
theorem IsCentralPoint.inv {g : WithConv (H →ₐ[R] A)} (hg : IsCentralPoint g) :
    IsCentralPoint g⁻¹ := by
  intro B _ _ φ h
  rw [map_inv]
  exact (hg φ h).inv_left

variable (R H A) in
/-- The **center** of the functor of points, as a subgroup of the group of `A`-points.

Its elements are the points that stay central after every change of value algebra, so the
construction is natural in `A` (`TauCeti.HopfAlgebra.mapValue_mem_center`). It is contained in,
and in general strictly smaller than, the abstract center of the group `G(A)`. -/
noncomputable def center : Subgroup (WithConv (H →ₐ[R] A)) where
  carrier := {g | IsCentralPoint g}
  mul_mem' hg hg' := IsCentralPoint.mul hg hg'
  one_mem' := isCentralPoint_one
  inv_mem' hg := IsCentralPoint.inv hg

@[simp]
theorem mem_center {g : WithConv (H →ₐ[R] A)} : g ∈ center R H A ↔ IsCentralPoint g :=
  Iff.rfl

/-- Multiplication by a central point on the left does not change whether a point is central. -/
theorem IsCentralPoint.isCentralPoint_mul_iff_right {g g' : WithConv (H →ₐ[R] A)}
    (hg : IsCentralPoint g) : IsCentralPoint (g * g') ↔ IsCentralPoint g' :=
  Subgroup.mul_mem_cancel_left (center R H A) hg

/-- Multiplication by a central point on the right does not change whether a point is central. -/
theorem IsCentralPoint.isCentralPoint_mul_iff_left {g g' : WithConv (H →ₐ[R] A)}
    (hg' : IsCentralPoint g') : IsCentralPoint (g * g') ↔ IsCentralPoint g :=
  Subgroup.mul_mem_cancel_right (center R H A) hg'

/-- The center of the functor of points is contained in the abstract center of the group of
`A`-points. The inclusion is generally strict: an abstractly central point need not stay central
over larger value algebras. -/
theorem center_le_center : center R H A ≤ Subgroup.center (WithConv (H →ₐ[R] A)) :=
  fun _ hg ↦ Subgroup.mem_center_iff.mpr fun h ↦ ((mem_center.mp hg).commute h).symm

/-- The universally central points form a commutative group. -/
noncomputable instance instIsMulCommutativeCenter : IsMulCommutative (center R H A) :=
  IsMulCommutative.of_setLike_mul_comm fun _ ha b _ ↦ ((mem_center.mp ha).commute b).eq

/-- The **central twist** of a homomorphism `f` to the group of `A`-points by a homomorphism `z`
to its center: the homomorphism `m ↦ z(m) f(m)`. -/
noncomputable def centralTwist {M : Type*} [Monoid M] (z : M →* center R H A)
    (f : M →* WithConv (H →ₐ[R] A)) : M →* WithConv (H →ₐ[R] A) :=
  ((center R H A).subtype.comp z).noncommCoprod f
      (fun m m' ↦ (mem_center.1 (z m).property).commute (f m')) |>.comp
    ((MonoidHom.id M).prod (MonoidHom.id M))

/-- The value of a central twist. -/
@[simp]
theorem centralTwist_apply {M : Type*} [Monoid M] (z : M →* center R H A)
    (f : M →* WithConv (H →ₐ[R] A)) (m : M) : centralTwist z f m = z m * f m :=
  (rfl)

/-- The twist by the trivial homomorphism is the identity. -/
@[simp]
theorem centralTwist_one {M : Type*} [Monoid M] (f : M →* WithConv (H →ₐ[R] A)) :
    centralTwist 1 f = f :=
  MonoidHom.ext fun m ↦ by simp

open scoped IsMulCommutative in
/-- Twisting by `z` and then by `z'` is twisting by `z' * z`. -/
@[simp]
theorem centralTwist_centralTwist {M : Type*} [Monoid M] (z z' : M →* center R H A)
    (f : M →* WithConv (H →ₐ[R] A)) :
    centralTwist z' (centralTwist z f) = centralTwist (z' * z) f :=
  MonoidHom.ext fun m ↦ by simp [mul_assoc]

/-- Precomposition commutes with central twists. -/
@[simp]
theorem centralTwist_comp {M N : Type*} [Monoid M] [Monoid N] (z : M →* center R H A)
    (f : M →* WithConv (H →ₐ[R] A)) (g : N →* M) :
    (centralTwist z f).comp g = centralTwist (z.comp g) (f.comp g) :=
  MonoidHom.ext fun n ↦ by simp

/-- The center is natural in the value algebra. -/
theorem mapValue_mem_center {B : Type x} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B)
    {g : WithConv (H →ₐ[R] A)} (hg : g ∈ center R H A) :
    AlgHom.mapValue φ g ∈ center R H B :=
  (mem_center.mp hg).mapValue φ

end Group

section Universal

variable {R : Type u} {H : Type v} {A : Type w}
variable [CommRing R] [CommRing H] [_root_.Bialgebra R H] [CommRing A] [Algebra R A]

/-- **A single value algebra decides centrality.** A point `g` of `Spec H` over `A` is central
exactly when its image over `A ⊗[R] H` commutes with the tautological point `h ↦ 1 ⊗ₜ h`.

Every pair consisting of an `A`-algebra `B` and a `B`-point of `Spec H` is the same thing as an
algebra map `A ⊗[R] H →ₐ[R] B`, and the convolution product is functorial in the value algebra,
so the universal case implies all the others. -/
theorem isCentralPoint_iff_commute_includeRight (g : WithConv (H →ₐ[R] A)) :
    IsCentralPoint g ↔
      Commute
        (AlgHom.mapValue
          (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := H)) g)
        (toConv (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := H))) := by
  refine ⟨fun hg ↦ hg _ _, fun hg B _ _ φ h ↦ ?_⟩
  simpa [AlgHom.mapValue_apply, ← AlgHom.comp_assoc] using
    hg.map (AlgHom.mapValue (H := H) (Algebra.TensorProduct.productMap φ h.ofConv))

/-- **Centrality can be tested after a map of value algebras** `φ : A → B` for which
`A ⊗[R] H → B ⊗[R] H` is injective, for instance if `φ` has an `R`-linear left inverse: a point of
`Spec H` over `A` is central exactly when its image over `B` is. -/
theorem isCentralPoint_mapValue_iff_of_rTensor_injective {B : Type x} [CommRing B] [Algebra R B]
    {φ : A →ₐ[R] B} (hφ : Function.Injective (φ.toLinearMap.rTensor H))
    {g : WithConv (H →ₐ[R] A)} :
    IsCentralPoint (AlgHom.mapValue φ g) ↔ IsCentralPoint g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapValue φ⟩
  rw [isCentralPoint_iff_commute_includeRight] at h ⊢
  let ψ : A ⊗[R] H →ₐ[R] B ⊗[R] H := Algebra.TensorProduct.map φ (AlgHom.id R H)
  have hψ : Function.Injective ψ := by
    have hmap : ψ.toLinearMap = φ.toLinearMap.rTensor H :=
      TensorProduct.ext' fun a x ↦ by simp [ψ]
    rwa [← AlgHom.coe_toLinearMap, hmap]
  refine (commute_map_iff (AlgHom.mapValue_injective (H := H) hψ)).1 ?_
  convert h using 1 <;>
    exact ofConv_injective (AlgHom.ext fun x ↦ by simp [ψ, AlgHom.mapValue_apply])

/-- **Centrality can be tested after an injective map of value algebras**, for a flat affine group:
if `φ : A → B` is injective, then a point over `A` is central exactly when its image over `B` is. -/
theorem isCentralPoint_mapValue_iff [Module.Flat R H] {B : Type x} [CommRing B] [Algebra R B]
    {φ : A →ₐ[R] B} (hφ : Function.Injective φ) {g : WithConv (H →ₐ[R] A)} :
    IsCentralPoint (AlgHom.mapValue φ g) ↔ IsCentralPoint g :=
  isCentralPoint_mapValue_iff_of_rTensor_injective
    (Module.Flat.rTensor_preserves_injective_linearMap φ.toLinearMap hφ)

/-- **Centrality can be tested on a schematically dominant homomorphism.** Let `f : H → K` be the
injective coordinate map of a homomorphism `G' → G`, and let `A` be a flat `R`-algebra. If the image
over `A ⊗[R] K` of a point `g ∈ G(A)` commutes with the image of the tautological point of `G'`,
then `g` is central. -/
theorem isCentralPoint_of_commute_mapDomain {K : Type x} [CommRing K] [_root_.Bialgebra R K]
    [Module.Flat R A] {g : WithConv (H →ₐ[R] A)} {f : H →ₐc[R] K} (hf : Function.Injective f)
    (hg : Commute
      (AlgHom.mapValue (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := K)) g)
      (BialgHom.mapDomain f
        (toConv (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := K))))) :
    IsCentralPoint g := by
  rw [isCentralPoint_iff_commute_includeRight]
  have hf' : Function.Injective (Algebra.TensorProduct.map (AlgHom.id R A) (f : H →ₐ[R] K)) := by
    rw [AlgHom.coe_tensorProduct_map_id]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hf
  refine Commute.of_map (AlgHom.mapValue_injective hf') ?_
  convert hg using 1 <;> ext x <;> simp [BialgHom.mapDomain_apply, AlgHom.mapValue_apply]

/-- **A schematically dominant affine-group homomorphism carries central points to central
points**, over any commutative ring `R` and with values in any flat `R`-algebra. On coordinate
rings: if `g : K → A` is central and `f : H → K` is injective, then `g ∘ f` is central. -/
theorem IsCentralPoint.mapDomain_of_injective {K : Type x} [CommRing K] [_root_.Bialgebra R K]
    [Module.Flat R A] {g : WithConv (K →ₐ[R] A)} (hg : IsCentralPoint g) {f : H →ₐc[R] K}
    (hf : Function.Injective f) : IsCentralPoint (BialgHom.mapDomain f g) := by
  refine isCentralPoint_of_commute_mapDomain hf ?_
  rw [← BialgHom.mapDomain_mapValue_apply]
  exact (hg.commute_mapValue _ _).map (BialgHom.mapDomain f)

/-- **Dominant homomorphisms preserve central homomorphisms after a flat base change.** Let `S` be a
flat `k`-algebra, let `φ` be the injective coordinate map of a homomorphism `G → G'` over `k`, and
let `ν` be the coordinate map of a homomorphism from a flat affine monoid over `S` to `G_S`. If `ν`
is central, then so is its composite with `G_S → G'_S`. -/
theorem IsCentralPoint.comp_tensorProduct_map_of_injective {k S K K' B : Type*} [CommSemiring k]
    [CommRing S] [Algebra k S] [Module.Flat k S] [CommSemiring K] [_root_.Bialgebra k K]
    [CommSemiring K'] [_root_.Bialgebra k K'] [CommRing B] [_root_.Bialgebra S B] [Module.Flat S B]
    {ν : S ⊗[k] K →ₐc[S] B} (hν : IsCentralPoint (toConv ν.toAlgHom)) {φ : K' →ₐc[k] K}
    (hφ : Function.Injective φ) :
    IsCentralPoint
      (toConv (ν.comp (Bialgebra.TensorProduct.map (BialgHom.id S S) φ)).toAlgHom) := by
  have hφS : Function.Injective (Bialgebra.TensorProduct.map (BialgHom.id S S) φ) := by
    rw [BialgHom.coe_tensorProduct_map_id]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hφ
  have h := hν.mapDomain_of_injective hφS
  rwa [BialgHom.mapDomain_apply, ofConv_toConv, ← BialgHom.comp_toAlgHom] at h

end Universal

section Cocommutative

variable {R : Type u} {H : Type v}
variable [CommSemiring R] [CommSemiring H] [_root_.Bialgebra R H]

/-- The convolution product of the two tensor-factor points, taken in the other order, is the
comultiplication followed by the flip of the tensor factors. -/
theorem convMul_includeRight_includeLeft :
    toConv (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := H)) *
        toConv (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := H)) =
      toConv ((Algebra.TensorProduct.comm R H H).toAlgHom.comp
        (_root_.Bialgebra.comulAlgHom R H)) := by
  simpa using (AlgHom.toConv_comp_comulAlgHom
    (Algebra.TensorProduct.comm R H H).toAlgHom).symm

variable (R H) in
/-- **The two tensor-factor points of `H` commute exactly when `H` is cocommutative.** The two
convolution products are the comultiplication and its flip, so their equality is precisely
cocommutativity. -/
theorem commute_includeLeft_includeRight_iff_isCocomm :
    Commute (toConv (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := H)))
        (toConv (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := H))) ↔
      _root_.Coalgebra.IsCocomm R H := by
  rw [commute_iff_eq, ← Bialgebra.comulPoint_eq_include_mul]
  rw [convMul_includeRight_includeLeft]
  constructor
  · intro h
    refine ⟨LinearMap.ext fun x ↦ ?_⟩
    have hx := congrArg (fun f ↦ f.ofConv x) h
    simpa [← AlgEquiv.coe_toLinearEquiv, Algebra.TensorProduct.comm_toLinearEquiv] using hx.symm
  · intro _
    refine congrArg toConv (AlgHom.ext fun x ↦ ?_)
    simp [← AlgEquiv.coe_toLinearEquiv, Algebra.TensorProduct.comm_toLinearEquiv]

end Cocommutative

section Tautological

variable {R : Type u} {H : Type v}
variable [CommRing R] [CommRing H] [_root_.Bialgebra R H]

variable (R H) in
/-- **The tautological point is central exactly when `H` is cocommutative**, that is, exactly
when the group functor of `Spec H` is commutative. -/
theorem isCentralPoint_id_iff_isCocomm :
    IsCentralPoint (toConv (AlgHom.id R H)) ↔ _root_.Coalgebra.IsCocomm R H := by
  rw [isCentralPoint_iff_commute_includeRight]
  simpa [AlgHom.mapValue_apply] using commute_includeLeft_includeRight_iff_isCocomm R H

end Tautological

section Coordinates

variable {R : Type u} {H : Type v} {A : Type w}
variable [CommRing R] [CommRing H] [_root_.Bialgebra R H] [CommRing A] [Algebra R A]

/-- **Centrality in coordinates.** A point `g` of `Spec H` over `A` is central exactly when
`g ⊗ id` takes the same value on the comultiplication of every `x : H` and on its flip.

The two sides are the coordinate forms of the two convolution products of
`TauCeti.HopfAlgebra.isCentralPoint_iff_commute_includeRight`. -/
theorem isCentralPoint_iff_forall_map_comul_eq (g : WithConv (H →ₐ[R] A)) :
    IsCentralPoint g ↔ ∀ x : H,
      Algebra.TensorProduct.map g.ofConv (AlgHom.id R H) (Coalgebra.comul (R := R) x) =
        Algebra.TensorProduct.map g.ofConv (AlgHom.id R H)
          (TensorProduct.comm R H H (Coalgebra.comul (R := R) x)) := by
  have hleft :
      AlgHom.mapValue
          (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := H)) g *
        toConv (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := H)) =
      toConv ((Algebra.TensorProduct.map g.ofConv (AlgHom.id R H)).comp
        (_root_.Bialgebra.comulAlgHom R H)) := by
    rw [AlgHom.toConv_comp_comulAlgHom]
    simp only [AlgHom.mapValue_apply]
    rw [Algebra.TensorProduct.map_comp_includeLeft,
      Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id]
  have hright :
      toConv (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := H)) *
        AlgHom.mapValue
          (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := H)) g =
      toConv ((Algebra.TensorProduct.map g.ofConv (AlgHom.id R H)).comp
        ((Algebra.TensorProduct.comm R H H).toAlgHom.comp
          (_root_.Bialgebra.comulAlgHom R H))) := by
    have h := congrArg
      (AlgHom.mapValue (H := H) (Algebra.TensorProduct.map g.ofConv (AlgHom.id R H)))
      (convMul_includeRight_includeLeft (R := R) (H := H))
    simpa only [map_mul, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_assoc,
      Algebra.TensorProduct.map_comp_includeLeft,
      Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id] using h
  rw [isCentralPoint_iff_commute_includeRight, commute_iff_eq, hleft, hright,
    toConv_injective.eq_iff, DFunLike.ext_iff]
  exact forall_congr' fun x ↦ by
    simp [← AlgEquiv.coe_toLinearEquiv, Algebra.TensorProduct.comm_toLinearEquiv]

end Coordinates

end HopfAlgebra

end TauCeti
