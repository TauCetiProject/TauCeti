/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Flat.IsBaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Cohomology and base change in degree zero on a two-affine cover

Let `X` be a scheme over a commutative ring `R`, covered by two affine opens `U` and `V` whose
intersection is affine, and let `M` be a quasi-coherent sheaf on `X`. For every ring map
`R → R'`, with base change `Y = X ×_R R'` and projection `g : Y ⟶ X`, this file proves that if
`H¹(X, M) = 0` and the sections `Γ(M, U ∩ V)` are flat over `R`, then the canonical map

`R' ⊗_R H⁰(X, M) ⟶ H⁰(Y, g^* M)`

is bijective. No flatness of `R → R'` is assumed. If moreover `Γ(M, U)` and `Γ(M, V)` are flat
over `R`, then `H⁰(X, M)` is a flat `R`-module
(`TauCeti.AlgebraicGeometry.flat_cohomology_zero_of_subsingleton_cohomology_one`), and the
vanishing of `H¹` itself persists after every base change
(`TauCeti.AlgebraicGeometry.subsingleton_cohomology_one_pullback`). This is the degree-zero case
of cohomology and base change when the cohomology above it vanishes: for a family `X → Spec R`
with such a cover, coefficients with flat sections and vanishing `H¹` have a flat module of global
sections, whose formation commutes with every base change. Flatness of the sections over an open
`W` is stated for the `R`-module `((sectionsBasePresheafFunctor R).obj M).obj (op W)`, whose
carrier is `Γ(M, W)` with `R` acting through `Scheme.baseRingToStructurePresheaf`.

Combined with the semicontinuity of `H¹` on the fibres
(`TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity`), this gives the relative-dimension-one form
of cohomology and base change. Suppose that the sections of `M` over `U`, `V` and `U ∩ V` are flat
over `R` and that `H¹(X, M)` is a finite `R`-module. If `H¹` of `M` vanishes on every closed fibre
`X ×_R κ(p)`, then `H¹(X, M) = 0`, so `H⁰(X, M)` is flat and commutes with every base change. It is
projective when it is finitely presented, so it is the module of sections of a locally free sheaf
on `Spec R`, and the dimension of `H⁰` on the fibres is locally constant. If `H¹` vanishes on a
single fibre `X ×_R κ(p)`, then after base change to `R_f` for some `f ∉ p`, that is over a basic
open neighbourhood `D(f)` of `p`, the first cohomology vanishes and `H⁰` is flat over `R_f`.
Flatness of the sections over the two charts and their overlap persists after base change
(`AlgebraicGeometry.Scheme.Hom.flat_sectionsBase_pullback`), so the base change theorem above also
applies over `D(f)`.

The proof uses the Mayer–Vietoris sequence of the cover. Since `H¹(X, M) = 0`, it gives a short
exact sequence of `R`-modules

`0 → H⁰(X, M) → Γ(M, U) × Γ(M, V) → Γ(M, U ∩ V) → 0`,

and over `Y` a left exact sequence `0 → H⁰(Y, g^* M) → Γ(g^* M, g⁻¹ U) × Γ(g^* M, g⁻¹ V) →
Γ(g^* M, g⁻¹ (U ∩ V))`. On affine opens, sections of `g^* M` are the base change of sections of
`M` (`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSections`), with no flatness hypothesis.
Since `Γ(M, U ∩ V)` is flat, tensoring the first sequence with `R'` keeps it exact, and the five
lemma identifies `R' ⊗_R H⁰(X, M)` with `H⁰(Y, g^* M)`
(`IsBaseChange.of_left_exact_of_surjective`).

## Main results

* `TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one`:
  the base change map on `H⁰` is bijective along every ring map when `H¹(X, M) = 0` and
  `Γ(M, U ∩ V)` is flat.
* `TauCeti.AlgebraicGeometry.finrank_cohomology_zero_pullback_eq_finrank_fiber`: when
  `H¹(X, M) = 0`, the dimension of `H⁰` on the fibre at `p` is the dimension of `κ(p) ⊗_R H⁰(X, M)`.
* `TauCeti.AlgebraicGeometry.flat_cohomology_zero_of_forall_isMaximal`: if `H¹` vanishes on
  every closed fibre, then `H¹(X, M) = 0` and `H⁰(X, M)` is flat.
* `TauCeti.AlgebraicGeometry.rankAtStalk_cohomology_zero_of_forall_isMaximal`: if `H¹` vanishes on
  every closed fibre and `H⁰` has dimension `d` on all of them, then a finite module `H⁰(X, M)` has
  rank `d` at every prime.
* `TauCeti.AlgebraicGeometry.finitePresentation_cohomology_zero_of_forall_isMaximal`: if `H¹`
  vanishes on every closed fibre and the dimension of `H⁰` is the same on all of them, then a
  finite module `H⁰(X, M)` is finitely presented.
* `TauCeti.AlgebraicGeometry.projective_cohomology_zero_of_forall_isMaximal`: if `H¹` vanishes on
  every closed fibre, then the finitely presented module `H⁰(X, M)` is projective.
* `TauCeti.AlgebraicGeometry.isLocallyConstant_finrank_cohomology_zero_fiber`: under the same
  hypotheses, the dimension of `H⁰` on the fibres is a locally constant function on `Spec R`.
* `TauCeti.AlgebraicGeometry.exists_notMem_flat_cohomology_zero_away`: if `H¹` vanishes on the
  fibre at `p`, then over some basic open neighbourhood `D(f)` of `p` the first cohomology vanishes
  and `H⁰` is flat over `R_f`.
* `TauCeti.AlgebraicGeometry.exists_basis_of_cohomology_closedFiber` and
  `TauCeti.AlgebraicGeometry.exists_basis_lifting_cohomology_closedFiber`: over a local ring, when
  `Hⁿ(X, M)` is finite flat and commutes with base change to the residue field, a basis of `Hⁿ` of
  the closed fibre lifts to a basis of `Hⁿ(X, M)`, and any lifts of its members form one.

## References

* R. Hartshorne, *Algebraic Geometry*, Theorem III.12.11 (cohomology and base change).
* D. Mumford, *Abelian Varieties*, Section 5.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite TensorProduct
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

section BaseChange

variable {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
  {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))

include H in
/-- **Cohomology and base change in degree zero.** Let `X` be a scheme over `R` covered by affine
opens `U` and `V` with affine intersection, let `M` be a quasi-coherent sheaf on `X` whose
sections over `U ∩ V` are a flat `R`-module, and let `Y = X ×_R R'` be the base change along any
ring map `R → R'`. If `H¹(X, M) = 0`, then the canonical map
`R' ⊗_R H⁰(X, M) ⟶ H⁰(Y, g^* M)`, `r' ⊗ x ↦ r' • g^* x`, is bijective.

No flatness of `R → R'` is assumed: flatness of the coefficients over `U ∩ V` and the vanishing of
`H¹` make the Mayer–Vietoris sequence computing `H⁰` stay exact after every base change. -/
theorem bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one (M : X.Modules)
    [M.IsQuasicoherent] {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)))]
    [Subsingleton (Cohomology M 1)] :
    Function.Bijective (cohomologyBaseChange H.toCommSq M 0) := by
  -- The actions of `R` on sections over `X`, and of `R'` and `R` on sections over `Y`.
  let : ∀ W : X.Opens, Algebra R Γ(X, W) := fun W ↦
    ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let : ∀ W : X.Opens, Module R Γ(M, W) := fun W ↦ sectionsBaseModule R M W
  have : ∀ W : X.Opens, IsScalarTower R Γ(X, W) Γ(M, W) :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  have : ∀ W : X.Opens, IsScalarTower R Γ(X, ⊤) Γ(M, W) := isScalarTower_sections R M
  have := isScalarTower_cohomology R X M 0
  let : ∀ W' : Y.Opens, Algebra R' Γ(Y, W') := fun W' ↦
    ((Y.baseRingToStructurePresheaf R').app (op W')).hom.toAlgebra
  let : ∀ W' : Y.Opens, Module R' Γ((Scheme.Modules.pullback g).obj M, W') := fun W' ↦
    sectionsBaseModule R' ((Scheme.Modules.pullback g).obj M) W'
  have : ∀ W' : Y.Opens, IsScalarTower R' Γ(Y, W') Γ((Scheme.Modules.pullback g).obj M, W') :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  have : ∀ W' : Y.Opens, IsScalarTower R' Γ(Y, ⊤) Γ((Scheme.Modules.pullback g).obj M, W') :=
    isScalarTower_sections R' ((Scheme.Modules.pullback g).obj M)
  have := isScalarTower_cohomology R' Y ((Scheme.Modules.pullback g).obj M) 0
  let : ∀ W' : Y.Opens, Module R Γ((Scheme.Modules.pullback g).obj M, W') := fun _ ↦
    Module.compHom _ (algebraMap R R')
  have : ∀ W' : Y.Opens, IsScalarTower R R' Γ((Scheme.Modules.pullback g).obj M, W') :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module R (Cohomology ((Scheme.Modules.pullback g).obj M) 0) :=
    Module.compHom _ (algebraMap R R')
  have : IsScalarTower R R' (Cohomology ((Scheme.Modules.pullback g).obj M) 0) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat R Γ(M, U ⊓ V) := ‹_›
  have hUV' : g ⁻¹ᵁ U ⊔ g ⁻¹ᵁ V = ⊤ := by simp [← Scheme.Hom.preimage_sup, hUV]
  -- The pullback map on `H⁰`, as an `R`-linear map; its scalar extension is the base change map.
  let h₁ : Cohomology M 0 →ₗ[R] Cohomology ((Scheme.Modules.pullback g).obj M) 0 :=
    (LinearMap.liftBaseChangeEquiv R').symm (cohomologyBaseChange H.toCommSq M 0)
  have h₁_apply (x : Cohomology M 0) : h₁ x = g.cohomologyPullback M 0 x := by simp [h₁]
  have hlift : h₁.liftBaseChange R' = cohomologyBaseChange H.toCommSq M 0 :=
    (LinearMap.liftBaseChangeEquiv R').apply_symm_apply _
  -- The rows `0 → H⁰ → Γ(U) × Γ(V) → Γ(U ∩ V)` on `X` and on `Y`, and the vertical pullbacks.
  let σU := g.pullbackSectionsBaseLinear M U H.toCommSq
  let σV := g.pullbackSectionsBaseLinear M V H.toCommSq
  have hσU := g.pullbackSectionsBaseLinear_apply M U H.toCommSq
  have hσV := g.pullbackSectionsBaseLinear_apply M V H.toCommSq
  have comm₁ := mayerVietorisSectionsRestrictionLinear_comm_cohomologyPullback (R' := R') M U V
    σU σV h₁ hσU hσV h₁_apply
  -- The preimage `g ⁻¹ᵁ (U ⊓ V)` is definitionally `g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V`, the overlap on which the
  -- Mayer–Vietoris difference over `Y` lands.
  have comm₂ := mayerVietorisSectionsDifferenceLinear_comm_pullbackSections (R' := R') M U V σU σV
    (g.pullbackSectionsBaseLinear M (U ⊓ V) H.toCommSq) hσU hσV
    (g.pullbackSectionsBaseLinear_apply M (U ⊓ V) H.toCommSq)
  rw [← hlift]
  apply IsBaseChange.liftBaseChange_bijective
  exact IsBaseChange.of_left_exact_of_surjective R' comm₁ comm₂
    (IsBaseChange.prodMap (S := R') σU σV (g.isBaseChange_pullbackSections M U H hU)
      (g.isBaseChange_pullbackSections M V H hV))
    (g.isBaseChange_pullbackSections M (U ⊓ V) H hInter).liftBaseChange_injective
    (exact_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv M U V hUV)
    (mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv_injective M U V hUV)
    (mayerVietorisSectionsDifferenceLinear_surjective M U V hUV)
    (exact_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv _ _ _ hUV')
    (mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv_injective _ _ _ hUV')

end BaseChange

section Fiber

variable (p : PrimeSpectrum R) {Y : Scheme.{u}} [Y.Over (Spec (.of p.asIdeal.ResidueField))]
  {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of p.asIdeal.ResidueField)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))

include H in
/-- On a two-affine cover with affine intersection, if `H¹(X, M) = 0` and the sections of `M`
over `U ∩ V` are flat over `R`, then the dimension of `H⁰` of `M` on the fibre `Y = X ×_R κ(p)`
is the dimension of the fibre `κ(p) ⊗_R H⁰(X, M)` of `H⁰(X, M)` at `p`. -/
theorem finrank_cohomology_zero_pullback_eq_finrank_fiber (M : X.Modules) [M.IsQuasicoherent]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hInter : IsAffineOpen (U ⊓ V))
    (hUV : U ⊔ V = ⊤) [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)))]
    [Subsingleton (Cohomology M 1)] :
    Module.finrank p.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback g).obj M) 0) =
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (Cohomology M 0)) :=
  (LinearEquiv.ofBijective _ (bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one
    H M hU hV hInter hUV)).finrank_eq.symm

end Fiber

section ClosedFiber

variable [IsLocalRing R] {Y : Scheme.{u}} [Y.Over (Spec (.of (IsLocalRing.ResidueField R)))]
  {g : Y ⟶ X} (H : CommSq g (Y ↘ Spec (.of (IsLocalRing.ResidueField R))) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
  (M : X.Modules) (n : ℕ)

/-- Transported through a bijective base change map, a basis vector `bᵢ` of `Hⁿ(Y, g^* M)` becomes
`1 ⊗ x` exactly when `x` pulls back to `bᵢ`. -/
private lemma one_tmul_eq_basis_map_symm_iff
    (h : Function.Bijective (cohomologyBaseChange (R := R) (R' := IsLocalRing.ResidueField R)
      (g := g) H M n))
    {ι : Type*} (b : Module.Basis ι (IsLocalRing.ResidueField R)
      (Cohomology ((Scheme.Modules.pullback g).obj M) n)) (x : Cohomology M n) (i : ι) :
    TensorProduct.mk R (IsLocalRing.ResidueField R) (Cohomology M n) 1 x =
      b.map (LinearEquiv.ofBijective _ h).symm i ↔ g.cohomologyPullback M n x = b i := by
  rw [TensorProduct.mk_apply, Module.Basis.map_apply, LinearEquiv.eq_symm_apply]
  exact Eq.congr_left ((cohomologyBaseChange_tmul H M n 1 x).trans (one_smul _ _))

variable [Module.Finite R (Cohomology M n)] [Module.Flat R (Cohomology M n)]

/-- **A basis of the closed fibre lifts to prescribed classes.** Over a local ring `R` with
residue field `k`, let `Hⁿ(X, M)` be finite and flat with injective base change to `Hⁿ(Y, g^* M)`,
for a scheme `Y` over `k` with a compatible map `g : Y ⟶ X`, such as the closed fibre. If classes
`vᵢ ∈ Hⁿ(X, M)` pull back to a basis of `Hⁿ(Y, g^* M)`, they form a basis of `Hⁿ(X, M)`. -/
theorem exists_basis_of_cohomology_closedFiber
    (h : Function.Injective (cohomologyBaseChange (R := R) (R' := IsLocalRing.ResidueField R)
      (g := g) H M n))
    {ι : Type*} (v : ι → Cohomology M n)
    (b : Module.Basis ι (IsLocalRing.ResidueField R)
      (Cohomology ((Scheme.Modules.pullback g).obj M) n))
    (hv : ∀ i, g.cohomologyPullback M n (v i) = b i) :
    ∃ b' : Module.Basis ι R (Cohomology M n), ∀ i, b' i = v i := by
  -- The pullbacks span the image of base change and include a basis, so base change is surjective.
  have hsurj : Function.Surjective (cohomologyBaseChange (R := R)
      (R' := IsLocalRing.ResidueField R) (g := g) H M n) :=
    LinearMap.range_eq_top.mp <| (range_cohomologyBaseChange H M n).trans <| top_unique <|
      b.span_eq.ge.trans <| Submodule.span_mono <| Set.range_subset_iff.mpr fun i ↦ ⟨v i, hv i⟩
  let b₀ := b.map (LinearEquiv.ofBijective _ ⟨h, hsurj⟩).symm
  have ht : (TensorProduct.mk R (IsLocalRing.ResidueField R) (Cohomology M n) 1) ∘ v = ⇑b₀ :=
    funext fun i ↦ (one_tmul_eq_basis_map_symm_iff H M n ⟨h, hsurj⟩ b (v i) i).mpr (hv i)
  have : Module.Free R (Cohomology M n) := Module.free_of_flat_of_isLocalRing
  have := Module.finitePresentation_of_projective R (Cohomology M n)
  apply Module.exists_basis_of_basis_baseChange v
  · rw [ht]
    exact b₀.linearIndependent
  · rw [ht]
    exact b₀.span_eq
  · exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective

/-- **A basis of the closed fibre lifts.** Over a local ring `R` with residue field `k`, let
`Hⁿ(X, M)` be finite and flat with bijective base change to `Hⁿ(Y, g^* M)`, for a scheme `Y` over
`k` with a compatible map `g : Y ⟶ X`, such as the closed fibre. Then every basis of
`Hⁿ(Y, g^* M)` is the pullback of a basis of `Hⁿ(X, M)`. -/
theorem exists_basis_lifting_cohomology_closedFiber
    (h : Function.Bijective (cohomologyBaseChange (R := R) (R' := IsLocalRing.ResidueField R)
      (g := g) H M n))
    {ι : Type*} (b : Module.Basis ι (IsLocalRing.ResidueField R)
      (Cohomology ((Scheme.Modules.pullback g).obj M) n)) :
    ∃ b' : Module.Basis ι R (Cohomology M n), ∀ i, g.cohomologyPullback M n (b' i) = b i := by
  obtain ⟨v, hv⟩ := (TensorProduct.mk_surjective R (Cohomology M n) (IsLocalRing.ResidueField R)
    IsLocalRing.residue_surjective).comp_left (b.map (LinearEquiv.ofBijective _ h).symm)
  have hp (i) : g.cohomologyPullback M n (v i) = b i :=
    (one_tmul_eq_basis_map_symm_iff H M n h b (v i) i).mp (congr_fun hv i)
  obtain ⟨b', hb⟩ := exists_basis_of_cohomology_closedFiber H M n h.injective v b hp
  exact ⟨b', fun i ↦ hb i ▸ hp i⟩

end ClosedFiber

section FibrewiseVanishing

variable (M : X.Modules) [M.IsQuasicoherent] {U V : X.Opens} (hU : IsAffineOpen U)
  (hV : IsAffineOpen V) (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)
  [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op U))]
  [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op V))]
  [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)))]
  [Module.Finite R (Cohomology M 1)]

include hU hV hInter hUV in
/-- **`H⁰` is flat when `H¹` vanishes on the closed fibres.** Let `X` be a scheme over `R`
covered by affine opens `U` and `V` with affine intersection, and let `M` be a quasi-coherent
sheaf on `X` whose sections over `U`, `V` and `U ∩ V` are flat over `R`, with `H¹(X, M)` a finite
`R`-module. If `H¹` of `M` vanishes on the fibre `X ×_R κ(p)` at every maximal ideal `p` of `R`,
then `H¹(X, M) = 0` (`subsingleton_cohomology_one_iff_forall_isMaximal`), so `H⁰(X, M)` is a flat
`R`-module. -/
theorem flat_cohomology_zero_of_forall_isMaximal
    (h : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1)) :
    Module.Flat R (Cohomology M 0) :=
  have := (subsingleton_cohomology_one_iff_forall_isMaximal M hU hV hInter hUV).mpr h
  flat_cohomology_zero_of_subsingleton_cohomology_one M U V hUV

include hU hV hInter hUV in
/-- **The rank of `H⁰` from the closed fibres.** Let `X` be a scheme over `R` covered by affine
opens `U` and `V` with affine intersection, and let `M` be a quasi-coherent sheaf on `X` whose
sections over `U`, `V` and `U ∩ V` are flat over `R`, with `H⁰(X, M)` and `H¹(X, M)` finite
`R`-modules. If at every maximal ideal `p` of `R` the fibre `X ×_R κ(p)` has vanishing `H¹` of `M`
and `H⁰` of `M` of the same dimension `d`, then `H⁰(X, M)` has rank `d` at every prime of `R`. -/
theorem rankAtStalk_cohomology_zero_of_forall_isMaximal
    [Module.Finite R (Cohomology M 0)] (d : ℕ)
    (h : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1))
    (hd : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal → Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0) = d) :
    Module.rankAtStalk (R := R) (Cohomology M 0) = fun _ ↦ d := by
  have := (subsingleton_cohomology_one_iff_forall_isMaximal M hU hV hInter hUV).mpr h
  have := flat_cohomology_zero_of_forall_isMaximal M hU hV hInter hUV h
  funext p
  obtain ⟨I, hI, hpI⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  let q : PrimeSpectrum R := ⟨I, hI.isPrime⟩
  rw [Module.rankAtStalk_eq_of_le_of_finite_of_flat (Cohomology M 0)
      ((PrimeSpectrum.asIdeal_le_asIdeal p q).mp hpI),
    ← Ideal.finrank_fiber_eq_rankAtStalk]
  exact (finrank_cohomology_zero_pullback_eq_finrank_fiber q (IsPullback.of_hasPullback _ _) M hU
    hV hInter hUV).symm.trans (hd q hI)

include hU hV hInter hUV in
/-- **A finite `H⁰` of constant fibre dimension is finitely presented.** Let `X` be a scheme over
`R` covered by affine opens `U` and `V` with affine intersection, and let `M` be a quasi-coherent
sheaf on `X` whose sections over `U`, `V` and `U ∩ V` are flat over `R`, with `H¹(X, M)` a finite
`R`-module. If at every maximal ideal `p` of `R` the fibre `X ×_R κ(p)` has vanishing `H¹` of `M`
and `H⁰` of `M` of the same dimension `d`, then `H⁰(X, M)` is finitely presented as soon as it is
finite. Over a Noetherian ring the condition on `d` is not needed. -/
theorem finitePresentation_cohomology_zero_of_forall_isMaximal
    [Module.Finite R (Cohomology M 0)] (d : ℕ)
    (h : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1))
    (hd : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal → Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0) = d) :
    Module.FinitePresentation R (Cohomology M 0) := by
  have := flat_cohomology_zero_of_forall_isMaximal M hU hV hInter hUV h
  exact .of_finite_of_flat_of_rankAtStalk_constant d fun _ _ ↦
    congrFun (rankAtStalk_cohomology_zero_of_forall_isMaximal M hU hV hInter hUV d h hd) _

include hU hV hInter hUV in
/-- **`H⁰` is locally free when `H¹` vanishes on the closed fibres.** Let `X` be a scheme over
`R` covered by affine opens `U` and `V` with affine intersection, and let `M` be a quasi-coherent
sheaf on `X` whose sections over `U`, `V` and `U ∩ V` are flat over `R`, with `H¹(X, M)` a finite
`R`-module. If `H¹` of `M` vanishes on the fibre `X ×_R κ(p)` at every maximal ideal `p` of `R`
and `H⁰(X, M)` is finitely presented, then `H⁰(X, M)` is a projective `R`-module.

In this situation `H¹(X, M) = 0` (`subsingleton_cohomology_one_iff_forall_isMaximal`), so the
formation of `H⁰(X, M)` also commutes with every base change of `R`
(`bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one`). -/
theorem projective_cohomology_zero_of_forall_isMaximal
    [Module.FinitePresentation R (Cohomology M 0)]
    (h : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1)) :
    Module.Projective R (Cohomology M 0) := by
  have := flat_cohomology_zero_of_forall_isMaximal M hU hV hInter hUV h
  exact Module.Flat.projective_of_finitePresentation

include hU hV hInter hUV in
/-- **The fibre dimension of `H⁰` is locally constant when `H¹` vanishes on the closed fibres.**
Under the hypotheses of `projective_cohomology_zero_of_forall_isMaximal`, the dimension of `H⁰`
of `M` on the fibre `X ×_R κ(p)` is a locally constant function of `p ∈ Spec R`: it is the rank
of the projective module `H⁰(X, M)` at `p`. -/
theorem isLocallyConstant_finrank_cohomology_zero_fiber
    [Module.FinitePresentation R (Cohomology M 0)]
    (h : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1)) :
    IsLocallyConstant fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0) := by
  -- `H¹(X, M) = 0` identifies the fibre dimension of `H⁰` with the rank of `H⁰(X, M)`.
  have := (subsingleton_cohomology_one_iff_forall_isMaximal M hU hV hInter hUV).mpr h
  have := flat_cohomology_zero_of_forall_isMaximal M hU hV hInter hUV h
  convert Module.isLocallyConstant_rankAtStalk (R := R) (M := Cohomology M 0) using 1
  funext p
  rw [finrank_cohomology_zero_pullback_eq_finrank_fiber p (IsPullback.of_hasPullback _ _) M hU hV
    hInter hUV, Ideal.finrank_fiber_eq_rankAtStalk]

include hU hV hInter hUV in
/-- **`H⁰` is flat near a point where `H¹` vanishes on the fibre.** Let `X` be a scheme over `R`
covered by affine opens `U` and `V` with affine intersection, and let `M` be a quasi-coherent
sheaf on `X` whose sections over `U`, `V` and `U ∩ V` are flat over `R`, with `H¹(X, M)` a finite
`R`-module. If `H¹` of `M` vanishes on the fibre `X ×_R κ(p)`, then there is `f ∉ p` such that,
over the basic open neighbourhood `D(f)` of `p`, that is after base change to `R_f`, `H¹` of `M`
vanishes and `H⁰` of `M` is a flat `R_f`-module.

The sections of the pullback of `M` over the preimages of `U`, `V` and `U ∩ V` remain flat over
`R_f` (`Scheme.Hom.flat_sectionsBase_pullback`), so the formation of this `H⁰` commutes with
every base change of `R_f` (`bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one`).
-/
theorem exists_notMem_flat_cohomology_zero_away (p : PrimeSpectrum R) {Y : Scheme.{u}}
    [Y.Over (Spec (.of p.asIdeal.ResidueField))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of p.asIdeal.ResidueField)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
    (h : Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) 1)) :
    ∃ f ∉ p.asIdeal,
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))))).obj M) 1) ∧
      Module.Flat (Localization.Away f)
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))))).obj M) 0) := by
  obtain ⟨f, hf, hsub⟩ := exists_notMem_subsingleton_cohomology_one_away M hU hV hInter hUV p H h
  refine ⟨f, hf, hsub, ?_⟩
  let g' := pullback.fst (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))))
  have H' : IsPullback g' (pullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) ↘
        Spec (.of (Localization.Away f))) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) :=
    IsPullback.of_hasPullback _ _
  have := g'.flat_sectionsBase_pullback M _ H' hU
  have := g'.flat_sectionsBase_pullback M _ H' hV
  -- The preimage `g' ⁻¹ᵁ (U ⊓ V)` is definitionally the overlap `g' ⁻¹ᵁ U ⊓ g' ⁻¹ᵁ V`.
  have : Module.Flat (Localization.Away f) (((sectionsBasePresheafFunctor (Localization.Away f)).obj
      ((Scheme.Modules.pullback g').obj M)).obj (op (g' ⁻¹ᵁ U ⊓ g' ⁻¹ᵁ V))) :=
    g'.flat_sectionsBase_pullback M _ H' hInter
  have hUV' : g' ⁻¹ᵁ U ⊔ g' ⁻¹ᵁ V = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, hUV, Scheme.Hom.preimage_top]
  exact flat_cohomology_zero_of_subsingleton_cohomology_one _ _ _ hUV'

end FibrewiseVanishing

end TauCeti.AlgebraicGeometry
