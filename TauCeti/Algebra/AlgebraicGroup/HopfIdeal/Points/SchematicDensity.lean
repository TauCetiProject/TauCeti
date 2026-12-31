/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.RingTheory.Flat.LocalCriterion

/-!
# Homomorphisms on flat subgroups that are dense in the geometric fibres

Let `G` be a flat affine group over a Noetherian ring `R`, and let `D → G` and `Kᵢ → G` be
homomorphisms from flat affine groups. Suppose that for every algebraically closed field `E` over
`R` the subgroup of `G(E)` that `D(E)` and all `Kᵢ(E)` generate is Zariski dense in `G_E`. This file
proves that a homomorphism from `G_S` to an affine monoid over `S` is determined by its restrictions
to `D_S` and `(Kᵢ)_S`, for every commutative `R`-algebra `S`. The algebra `S` need not be flat over
`R`, reduced or Noetherian. If `R → S` is injective, a homomorphism from `G_S` to `M_S`, for an
affine monoid `M` over `R`, is defined over `R` as soon as its restrictions to `D_S` and `(Kᵢ)_S`
are.

As in `TauCeti.HopfIdeal.vanishingIdeal_eq_bot_iff`, a subgroup of `G(E)` is Zariski dense in `G_E`
if its vanishing ideal is zero, that is, if a function on `G_E` which vanishes at all its points is
zero. If `G_E` is not reduced, this is stronger than density in the underlying topological space,
which does not suffice here.

If `G` is smooth and `S` is reduced, then homomorphisms from `G_S` are determined on geometric
fibres. In general they are not: over the dual numbers of a field there are automorphisms of
`G_S` different from the identity that reduce to it. The proof uses flatness instead. The
product of points of `D` and of the `Kᵢ` with values in flat `R`-algebras is a point `g` of `G` with
values in a flat `R`-algebra `A`, by taking tensor products of the algebras. The points `g`, as
maps `H → A` of flat `R`-modules, are jointly injective on every fibre, because every point of the
dense subgroup of `G(E)` is a specialization of one of them. By
`Module.Flat.eq_zero_of_forall_lTensor_residueField` they are then jointly injective after tensoring
with any `R`-module `Q`. Two homomorphisms that agree on `D_S` and `(Kᵢ)_S` agree at all points `g`,
over `S ⊗ A`, so they are equal, by the case `Q = S`. If the restrictions of a homomorphism
`G_S → M_S` are defined over `R`, then it sends every `g` to a point of `M` with values in `A`. The
case `Q = S / R` shows that it sends the functions on `M` to functions on `G`.

Homomorphisms are written contravariantly on coordinate rings.

## Main results

* `TauCeti.HopfIdeal.eq_zero_of_forall_lTensor_ofConv_eq_zero`: flat points which specialize to a
  subgroup with vanishing ideal zero in every geometric fibre detect zero in `Q ⊗ H`.
* `TauCeti.HopfIdeal.bialgHom_ext_baseChange_of_vanishingIdeal_eq_bot`: homomorphisms from `G_S` are
  determined on flat groups which generate a subgroup with vanishing ideal zero in every geometric
  fibre.
* `TauCeti.HopfIdeal.existsUnique_map_eq_of_vanishingIdeal_eq_bot`: a homomorphism from `G_S` is
  defined over `R` if its restrictions to such groups are.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique* IV₃, §11.10 (schematically
  dominant families of morphisms and their behaviour under base change).
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Section 4.1 (the use of
  schematic density for homomorphisms from split groups).
-/

public section

open WithConv
open scoped TensorProduct

universe u v

namespace TauCeti.HopfIdeal

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]

section Points

variable {P : ∀ (A : Type u) [CommRing A] [Algebra R A], Submonoid (WithConv (H →ₐ[R] A))}

variable (P) in
/-- The points of `G` with values in `E` that are specializations of a point of the family `P` with
values in a flat `R`-algebra. They form a submonoid if `P` is natural, since a tensor product of
flat algebras is flat. -/
private noncomputable def liftablePoints
    (hP : ∀ (A A' : Type u) [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
      (φ : A →ₐ[R] A'), ∀ γ ∈ P A, AlgHom.mapValue φ γ ∈ P A')
    (E : Type*) [CommRing E] [Algebra R E] : Submonoid (WithConv (H →ₐ[R] E)) where
  carrier := {γ | ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (_ : Module.Flat R A)
    (δ : WithConv (H →ₐ[R] A)) (ε : A →ₐ[R] E), δ ∈ P A ∧ AlgHom.mapValue ε δ = γ}
  one_mem' := ⟨R, inferInstance, inferInstance, inferInstance, 1, Algebra.ofId R E, one_mem _,
    map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨A, _, _, _, δ, ε, h, rfl⟩ ⟨A', _, _, _, δ', ε', h', rfl⟩
    refine ⟨A ⊗[R] A', _, _, inferInstance,
      AlgHom.mapValue Algebra.TensorProduct.includeLeft δ *
        AlgHom.mapValue Algebra.TensorProduct.includeRight δ',
      Algebra.TensorProduct.productMap ε ε',
      mul_mem (hP _ _ _ _ h) (hP _ _ _ _ h'), ?_⟩
    rw [map_mul, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue,
      Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

/-- **Flat points that specialize to a dense subgroup detect zero.** Let `G` be a flat affine group
over a Noetherian ring `R`, and let `π : D → G` and `xᵢ : Kᵢ → G` be homomorphisms from flat affine
groups over `R`. Suppose that for every algebraically closed field `E` over `R` the vanishing ideal
of the subgroup of `G(E)` that the images of `D(E)` and of all `Kᵢ(E)` generate is zero. Let `P` be
a natural family of submonoids of the groups `G(A)` which contains `π` and all `xᵢ`, regarded as
points of `G` with values in the coordinate rings of `D` and `Kᵢ`. If an element `y` of `Q ⊗ H`, for
an `R`-module `Q`, is sent to zero in `Q ⊗ A` by the points in `P A` for all flat `A`, then `y = 0`.
-/
theorem eq_zero_of_forall_lTensor_ofConv_eq_zero [IsNoetherianRing R] [Module.Flat R H]
    {L : Type u} [CommRing L] [HopfAlgebra R L] [Module.Flat R L] {π : H →ₐc[R] L}
    {ι : Sort*} {K : ι → Type u} [∀ i, CommRing (K i)] [∀ i, HopfAlgebra R (K i)]
    [∀ i, Module.Flat R (K i)] {x : ∀ i, H →ₐc[R] K i}
    (h : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
      vanishingIdeal (((π.mapDomain (A := E)).range ⊔ ⨆ i, ((x i).mapDomain (A := E)).range).map
        (AlgHom.baseChangePointsMulEquiv (K := E)).toMonoidHom) = ⊥)
    (hP : ∀ (A A' : Type u) [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
      (φ : A →ₐ[R] A'), ∀ γ ∈ P A, AlgHom.mapValue φ γ ∈ P A')
    (hπ : toConv (π : H →ₐ[R] L) ∈ P L) (hx : ∀ i, toConv (x i : H →ₐ[R] K i) ∈ P (K i))
    {Q : Type*} [AddCommGroup Q] [Module R Q] {y : Q ⊗[R] H}
    (hy : ∀ (A : Type u) [CommRing A] [Algebra R A] [Module.Flat R A], ∀ γ ∈ P A,
      γ.ofConv.toLinearMap.lTensor Q y = 0) : y = 0 := by
  -- Every point of the dense subgroup is a specialization of a flat point of the family.
  have hlift {K : Type u} [CommRing K] [HopfAlgebra R K] [Module.Flat R K] {x : H →ₐc[R] K}
      (hx : toConv (x : H →ₐ[R] K) ∈ P K) (E : Type u) [Field E] [Algebra R E] :
      ∀ g ∈ (x.mapDomain (A := E)).range, g ∈ liftablePoints P hP E := by
    rintro _ ⟨t, rfl⟩
    exact ⟨K, _, _, ‹_›, _, t.ofConv, hx, by rw [AlgHom.mapValue_apply, BialgHom.mapDomain_apply]⟩
  have hle (E : Type u) [Field E] [Algebra R E] :
      ∀ g ∈ (π.mapDomain (A := E)).range ⊔ ⨆ i, ((x i).mapDomain (A := E)).range,
        g ∈ liftablePoints P hP E := by
    intro g hg
    rw [sup_eq_iSup] at hg
    refine Subgroup.iSup_induction _ (C := (· ∈ liftablePoints P hP E)) hg ?_ (one_mem _)
      fun _ _ ↦ mul_mem
    rintro (_ | _) g hg
    · exact Subgroup.iSup_induction _ (C := (· ∈ liftablePoints P hP E)) hg
        (fun i ↦ hlift (hx i) E) (one_mem _) fun _ _ ↦ mul_mem
    · exact hlift hπ E g hg
  let J := {j : Σ A : CommAlgCat.{u} R, WithConv (H →ₐ[R] A) // Module.Flat R j.1 ∧ j.2 ∈ P j.1}
  have (j : J) : Module.Flat R j.val.1 := j.property.1
  refine Module.Flat.eq_zero_of_forall_lTensor_residueField
    (fun j : J ↦ j.val.2.ofConv.toLinearMap) (fun p _ x hx ↦ ?_) fun j ↦ hy _ _ j.property.2
  -- An element of a fibre of `H` killed by all points of `J` vanishes on the dense subgroup.
  let E := AlgebraicClosure p.ResidueField
  let i : p.ResidueField →ₗ[R] E :=
    (IsScalarTower.toAlgHom R p.ResidueField E).toLinearMap
  have hi : Function.Injective i := (algebraMap p.ResidueField E).injective
  refine (injective_iff_map_eq_zero _).mp
    (Module.Flat.rTensor_preserves_injective_linearMap (M := H) i hi) _
    (vanishingIdeal_eq_bot_iff.mp (h E) _ ?_)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨A, _, _, _, δ, ε, hδ, rfl⟩ := hle E g hg
  have key (y : p.ResidueField ⊗[R] H) :
      (AlgHom.baseChangePointsMulEquiv (K := E) (AlgHom.mapValue ε δ)).ofConv
        (i.rTensor H y) =
      AlgHom.liftEquiv R p.ResidueField A E ε (δ.ofConv.toLinearMap.lTensor _ y) := by
    induction y with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul s a => simp [i, Algebra.smul_def]
  refine (key x).trans ?_
  rw [hx ⟨⟨.of R A, δ⟩, ‹_›, hδ⟩, map_zero]

end Points

section Hom

variable {S B : Type*} [CommRing S] [Algebra R S]

/-- The value of the image of a point `γ` under `f`, over `S ⊗ A`. -/
private theorem ofConv_mapDomain_pointsLTensor [Semiring B] [Bialgebra S B]
    (f : B →ₐc[S] S ⊗[R] H) {A : Type*} [CommRing A] [Algebra R A] (γ : WithConv (H →ₐ[R] A))
    (b : B) : (f.mapDomain (AlgHom.pointsLTensor S γ)).ofConv b =
      γ.ofConv.toLinearMap.lTensor S (f b) := by
  rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.ofConv_pointsLTensor,
    BialgHom.coe_toAlgHom]
  induction f b with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul s a => simp

/-- **Homomorphisms are determined on flat subgroups that are dense in the geometric fibres.** Let
`G` be a flat affine group over a Noetherian ring `R`, and let `π : D → G` and `xᵢ : Kᵢ → G` be
homomorphisms from flat affine groups over `R`. Suppose that for every algebraically closed field
`E` over `R` the subgroup of `G(E)` that the images of `D(E)` and of all `Kᵢ(E)` generate is Zariski
dense in `G_E`, in the sense that its vanishing ideal is zero. Let `S` be a commutative `R`-algebra.
Two homomorphisms from `G_S` to an affine monoid over `S` are equal if they agree on `D_S` and on
all `(Kᵢ)_S`. -/
theorem bialgHom_ext_baseChange_of_vanishingIdeal_eq_bot [IsNoetherianRing R] [Module.Flat R H]
    {S B : Type*} [CommRing S] [Algebra R S] [Semiring B] [Bialgebra S B]
    {L : Type u} [CommRing L] [HopfAlgebra R L] [Module.Flat R L] {π : H →ₐc[R] L}
    {ι : Sort*} {K : ι → Type u} [∀ i, CommRing (K i)] [∀ i, HopfAlgebra R (K i)]
    [∀ i, Module.Flat R (K i)] {x : ∀ i, H →ₐc[R] K i}
    (h : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
      vanishingIdeal (((π.mapDomain (A := E)).range ⊔ ⨆ i, ((x i).mapDomain (A := E)).range).map
        (AlgHom.baseChangePointsMulEquiv (K := E)).toMonoidHom) = ⊥)
    {f g : B →ₐc[S] S ⊗[R] H}
    (hπ : (Bialgebra.TensorProduct.map (.id S S) π).comp f =
      (Bialgebra.TensorProduct.map (.id S S) π).comp g)
    (hx : ∀ i, (Bialgebra.TensorProduct.map (.id S S) (x i)).comp f =
      (Bialgebra.TensorProduct.map (.id S S) (x i)).comp g) : f = g := by
  -- The points of `G` at which `f` and `g` agree, over `S ⊗ A`.
  let P (A : Type u) [CommRing A] [Algebra R A] : Submonoid (WithConv (H →ₐ[R] A)) :=
    (MonoidHom.eqLocus (f.mapDomain.comp (AlgHom.pointsLTensor S))
      (g.mapDomain.comp (AlgHom.pointsLTensor S))).toSubmonoid
  have hP {A : Type u} [CommRing A] [Algebra R A] {γ : WithConv (H →ₐ[R] A)} : γ ∈ P A ↔
      f.mapDomain (AlgHom.pointsLTensor S γ) = g.mapDomain (AlgHom.pointsLTensor S γ) := .rfl
  have hmem {K : Type u} [CommRing K] [HopfAlgebra R K] {x : H →ₐc[R] K}
      (h : (Bialgebra.TensorProduct.map (.id S S) x).comp f =
        (Bialgebra.TensorProduct.map (.id S S) x).comp g) : toConv (x : H →ₐ[R] K) ∈ P K := by
    have hu : toConv (x : H →ₐ[R] K) = x.mapDomain (toConv (.id R K)) := by
      rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp]
    rw [hP, hu, ← BialgHom.mapDomain_pointsLTensor, ← MonoidHom.comp_apply,
      ← BialgHom.mapDomain_comp, h, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  ext b
  refine sub_eq_zero.mp (eq_zero_of_forall_lTensor_ofConv_eq_zero (P := P) h
    (fun A A' _ _ _ _ φ γ hγ ↦ ?_) (hmem hπ) (fun i ↦ hmem (hx i)) fun A _ _ _ γ hγ ↦ ?_)
  · rw [hP] at hγ ⊢
    rw [AlgHom.pointsLTensor_mapValue, BialgHom.mapDomain_mapValue_apply,
      BialgHom.mapDomain_mapValue_apply, hγ]
  · rw [map_sub, sub_eq_zero, ← ofConv_mapDomain_pointsLTensor, ← ofConv_mapDomain_pointsLTensor,
      hP.mp hγ]

/-- **Homomorphisms extend if they extend on flat subgroups that are dense in the geometric
fibres.** Let `G` be a flat affine group over a Noetherian ring `R`, and let `π : D → G` and
`xᵢ : Kᵢ → G` be homomorphisms from flat affine groups over `R`. Suppose that for every
algebraically closed field `E` over `R` the vanishing ideal of the subgroup of `G(E)` that the
images of `D(E)` and of all `Kᵢ(E)` generate is zero. Let `R → S` be injective, and let `F` be a
homomorphism from `G_S` to `M_S`, for an affine monoid `M` over `R`. If the restrictions of `F` to
`D_S` and to all `(Kᵢ)_S` are base changes of homomorphisms over `R`, then `F` is the base change of
a unique homomorphism from `G` to `M`. -/
theorem existsUnique_map_eq_of_vanishingIdeal_eq_bot [IsNoetherianRing R] [Module.Flat R H]
    [FaithfulSMul R S] [Semiring B] [Bialgebra R B]
    {L : Type u} [CommRing L] [HopfAlgebra R L] [Module.Flat R L] {π : H →ₐc[R] L}
    {ι : Sort*} {K : ι → Type u} [∀ i, CommRing (K i)] [∀ i, HopfAlgebra R (K i)]
    [∀ i, Module.Flat R (K i)] {x : ∀ i, H →ₐc[R] K i}
    (h : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
      vanishingIdeal (((π.mapDomain (A := E)).range ⊔ ⨆ i, ((x i).mapDomain (A := E)).range).map
        (AlgHom.baseChangePointsMulEquiv (K := E)).toMonoidHom) = ⊥)
    (F : S ⊗[R] B →ₐc[S] S ⊗[R] H)
    (hπ : ∃ f : B →ₐc[R] L, (Bialgebra.TensorProduct.map (.id S S) π).comp F =
      Bialgebra.TensorProduct.map (.id S S) f)
    (hx : ∀ i, ∃ f : B →ₐc[R] K i, (Bialgebra.TensorProduct.map (.id S S) (x i)).comp F =
      Bialgebra.TensorProduct.map (.id S S) f) :
    ∃! f : B →ₐc[R] H, Bialgebra.TensorProduct.map (.id S S) f = F := by
  -- The points of `G` whose images under `F` are defined over `A`.
  let P (A : Type u) [CommRing A] [Algebra R A] : Submonoid (WithConv (H →ₐ[R] A)) :=
    (MonoidHom.mrange (AlgHom.pointsLTensor (A := B) (T := A) S)).comap
      (F.mapDomain.comp (AlgHom.pointsLTensor S))
  have hP {A : Type u} [CommRing A] [Algebra R A] {γ : WithConv (H →ₐ[R] A)} : γ ∈ P A ↔
      ∃ δ : WithConv (B →ₐ[R] A),
        AlgHom.pointsLTensor S δ = F.mapDomain (AlgHom.pointsLTensor S γ) := .rfl
  have hmem {K : Type u} [CommRing K] [HopfAlgebra R K] {x : H →ₐc[R] K}
      (h : ∃ f : B →ₐc[R] K, (Bialgebra.TensorProduct.map (.id S S) x).comp F =
        Bialgebra.TensorProduct.map (.id S S) f) : toConv (x : H →ₐ[R] K) ∈ P K := by
    obtain ⟨f, hf⟩ := h
    have hu : toConv (x : H →ₐ[R] K) = x.mapDomain (toConv (.id R K)) := by
      rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp]
    refine hP.mpr ⟨f.mapDomain (toConv (.id R K)), ?_⟩
    rw [hu, ← BialgHom.mapDomain_pointsLTensor, ← BialgHom.mapDomain_pointsLTensor, ← hf,
      BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  have hS : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  have hF (b : B) : ∃ a : H, F (1 ⊗ₜ b) = 1 ⊗ₜ a := by
    -- The image of `F (1 ⊗ b)` in `(S / R) ⊗ H` vanishes at all points of `P`.
    let q := (LinearMap.range (Algebra.linearMap R S)).mkQ
    have hq : Function.Exact (Algebra.linearMap R S) q := LinearMap.exact_map_mkQ_range _
    have h0 : q.rTensor H (F (1 ⊗ₜ b)) = 0 := by
      refine eq_zero_of_forall_lTensor_ofConv_eq_zero (P := P) h
        (fun A A' _ _ _ _ φ γ hγ ↦ ?_) (hmem hπ) (fun i ↦ hmem (hx i)) fun A _ _ _ γ hγ ↦ ?_
      · obtain ⟨δ, hδ⟩ := hP.mp hγ
        refine hP.mpr ⟨AlgHom.mapValue φ δ, ?_⟩
        rw [AlgHom.pointsLTensor_mapValue, AlgHom.pointsLTensor_mapValue,
          BialgHom.mapDomain_mapValue_apply, hδ]
      · obtain ⟨δ, hδ⟩ := hP.mp hγ
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
          ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
          ← ofConv_mapDomain_pointsLTensor, ← hδ]
        have hq1 : q 1 = 0 := by simpa using hq.apply_apply_eq_zero (1 : R)
        simp [hq1]
    obtain ⟨z, hz⟩ := (rTensor_exact H hq (Submodule.mkQ_surjective _) _).mp h0
    refine ⟨TensorProduct.lid R H z, hz.symm.trans ?_⟩
    clear hz
    induction z with
    | add y z hy hz => simp only [map_add, TensorProduct.tmul_add, hy, hz]
    | tmul s a => simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  obtain ⟨f, hf, huniq⟩ := BialgHom.existsUnique_one_tmul_eq_of_adjoin_eq_top hS
    (s := Set.univ) (Algebra.adjoin_univ R B) F fun b _ ↦ hF b
  refine ⟨f, ?_, fun g hg ↦ huniq g fun b ↦ by simp [← hg]⟩
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun s b ↦ ?_)
  have h1 : s ⊗ₜ[R] b = s • (1 ⊗ₜ b) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, map_smul, map_smul]
  simp [hf]

end Hom

end TauCeti.HopfIdeal
