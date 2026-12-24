/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Restrict.Map

/-!
# Direct maps of twisted complexes, and their restrictions

Let `f : A → B` be a morphism of differential graded algebras, `m` a twisting cocycle over `A` on
generators `P`, and `m₁` its image `f ∘ m`, a twisting cocycle over `B`. A continuation cocycle `ν`
over `B` from `m₁` to a twisting cocycle `mQ` on generators `Q` induces, for every DG right module
`M` over `B`, the **direct map**

`f^* M ⊗ ⟨P⟩ → M ⊗ ⟨Q⟩`, `a ⊗ x ↦ ∑_y a ν(x, y) ⊗ y`

(`TauCeti.ContinuationCocycle.directHom`) from the twisted complex of `m` with coefficients in the
restriction of scalars `f^* M`: read the coefficients in `M` through `m₁`
(`TauCeti.TwistingCocycle.twistedCochainComplexIsoOfMapEq`), then apply the continuation map of `ν`.
This is the shape of the map induced on Morse complexes with differential graded coefficients by a
map of manifolds, where `f` is the map of loop chains.

The cocycle `m₁` is a variable, with an equation `m.map f = m₁`, because in practice the image
cocycle has a description of its own, for instance the Barraud–Cornea cocycle of a composite
collapse map. Restricting this equation to a set of generators gives an equation of the same shape
(`TauCeti.TwistingCocycle.map_restrict_eq`), so restricted direct maps are direct maps again, and no
transport along equalities of cocycles appears in their statements.

If `ν` never leaves the subcomplexes of sets `S ⊆ P` and `S' ⊆ Q` of generators, the direct map
restricts to them; if it never enters quotient complexes from outside, it descends to them. Both
are the direct maps of the restrictions of `ν`
(`TauCeti.ContinuationCocycle.ofRestrict_continuationHom_comp_directHom` and
`TauCeti.ContinuationCocycle.directHom_comp_toRestrict_continuationHom`).

## Main definitions

* `TauCeti.ContinuationCocycle.directHom`: the direct map of a continuation cocycle.

## Main results

* `TauCeti.ContinuationCocycle.twistedCochainComplexXEquiv_directHom_f`: the formula for the direct
  map on the underlying functions on the generators.
* `TauCeti.ContinuationCocycle.directHom_naturality`: it is natural in the module.
* `TauCeti.ContinuationCocycle.quasiIso_directHom_iff`: it is a quasi-isomorphism exactly when the
  continuation map is.
* `TauCeti.ContinuationCocycle.ofRestrict_continuationHom_comp_directHom`,
  `TauCeti.ContinuationCocycle.directHom_comp_toRestrict_continuationHom`: it commutes with the
  inclusions of subcomplexes and with the projections onto quotient complexes.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 9.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uB uM uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {P : Type uP} [Fintype P] {ind : P → ℤ}
  (f : DGAlgHom hA hB) {m : TwistingCocycle 𝒜 dA P ind} {m₁ : TwistingCocycle ℬ dB P ind}

namespace TwistingCocycle

/-- If `m₁` is the image of `m` under `f`, the restriction of `m₁` to a set `S` of generators is the
image of the restriction of `m`. -/
theorem map_restrict_eq (e : m.map f = m₁) (S : Set P) [DecidablePred (· ∈ S)]
    (hS : ∀ x y z, x ∈ S → z ∈ S → y ∉ S → m.m x y * m.m y z = 0)
    (hS₁ : ∀ x y z, x ∈ S → z ∈ S → y ∉ S → m₁.m x y * m₁.m y z = 0) :
    (m.restrict S hS).map f = m₁.restrict S hS₁ := by
  subst e
  exact (m.restrict_map f S hS).symm

end TwistingCocycle

namespace ContinuationCocycle

section RestrictIso

variable [DecidableEq P] (e : m.map f = m₁) (M : DGRightModuleCat.{uR, uB, uM} hB)

/-- Reading restricted coefficients through an image cocycle commutes with the inclusions of
subcomplexes: both are extension by zero of the underlying functions. -/
@[reassoc]
theorem ofRestrict_continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom (S : Set P)
    [DecidablePred (· ∈ S)] (hS : ∀ x y, x ∈ S → y ∉ S → m.m x y = 0)
    (hS₁ : ∀ x y, x ∈ S → y ∉ S → m₁.m x y = 0) :
    (ofRestrict m hA.map_one_eq_zero S hS).continuationHom
          ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule ≫
        (TwistingCocycle.twistedCochainComplexIsoOfMapEq f e M).hom =
      (TwistingCocycle.twistedCochainComplexIsoOfMapEq f
          (TwistingCocycle.map_restrict_eq f e S (m.mul_eq_zero_of_forall_eq_zero hS)
            (m₁.mul_eq_zero_of_forall_eq_zero hS₁)) M).hom ≫
        (ofRestrict m₁ hB.map_one_eq_zero S hS₁).continuationHom M.isDGRightModule :=
  TwistingCocycle.twistedCochainComplex_hom_ext _ _ fun n a ↦ by
    funext y
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_hom_f,
      continuationHom_f_apply, continuationMap_ofRestrict_apply]
    split_ifs
    · rfl
    · exact _root_.map_zero _

/-- Reading restricted coefficients through an image cocycle commutes with the projections onto
quotient complexes: both are restriction of the underlying functions. -/
@[reassoc]
theorem toRestrict_continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom (T : Set P)
    [DecidablePred (· ∈ T)] (hT : ∀ x y, x ∉ T → y ∈ T → m.m x y = 0)
    (hT₁ : ∀ x y, x ∉ T → y ∈ T → m₁.m x y = 0) :
    (toRestrict m hA.map_one_eq_zero T hT).continuationHom
          ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule ≫
        (TwistingCocycle.twistedCochainComplexIsoOfMapEq f
          (TwistingCocycle.map_restrict_eq f e T (m.mul_eq_zero_of_forall_eq_zero' hT)
            (m₁.mul_eq_zero_of_forall_eq_zero' hT₁)) M).hom =
      (TwistingCocycle.twistedCochainComplexIsoOfMapEq f e M).hom ≫
        (toRestrict m₁ hB.map_one_eq_zero T hT₁).continuationHom M.isDGRightModule :=
  TwistingCocycle.twistedCochainComplex_hom_ext _ _ fun n a ↦ by
    funext y
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_hom_f,
      continuationHom_f_apply, continuationMap_toRestrict_apply]

end RestrictIso

variable {Q : Type uP} [Fintype Q] {indQ : Q → ℤ} {mQ : TwistingCocycle ℬ dB Q indQ}
  (e : m.map f = m₁) (ν : ContinuationCocycle m₁ mQ)

/-- **The direct map of a continuation cocycle.** For a twisting cocycle `m` over `A` with image
`m₁` under `f : A → B`, a continuation cocycle `ν` over `B` from `m₁` to `mQ` and a DG right module
`M` over `B`, the morphism `f^* M ⊗ ⟨P⟩ ⟶ M ⊗ ⟨Q⟩` from the twisted complex of `m` with coefficients
in the restriction of scalars of `M` to the twisted complex of `mQ` with coefficients in `M`: read
the coefficients in `M` through `m₁`, then apply the continuation map of `ν`. -/
noncomputable def directHom (M : DGRightModuleCat.{uR, uB, uM} hB) :
    m.twistedCochainComplex ((DGRightModuleCat.restrictScalars f).obj M).differential
        ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule ⟶
      mQ.twistedCochainComplex M.differential M.isDGRightModule :=
  (TwistingCocycle.twistedCochainComplexIsoOfMapEq f e M).hom ≫ ν.continuationHom M.isDGRightModule

/-- The direct map is the isomorphism `twistedCochainComplexIsoOfMapEq` followed by the continuation
map. -/
theorem directHom_def (M : DGRightModuleCat.{uR, uB, uM} hB) :
    ν.directHom f e M =
      (TwistingCocycle.twistedCochainComplexIsoOfMapEq f e M).hom ≫
        ν.continuationHom M.isDGRightModule :=
  (rfl)

/-- On the underlying functions on the generators, the direct map applies the continuation map of
`ν` to the coefficients read in `M`: its value at `y` is `∑ x, a x · ν(x, y)`. -/
@[simp]
theorem twistedCochainComplexXEquiv_directHom_f (M : DGRightModuleCat.{uR, uB, uM} hB) (n : ℤ)
    (a : (m.twistedCochainComplex ((DGRightModuleCat.restrictScalars f).obj M).differential
      ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule).X n) :
    (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting M.isDGRightModule n
        (((ν.directHom f e M).f n).hom a) : Q → M) =
      continuationMap R M ν.ν fun x ↦ DGRightModuleCat.restrictScalarsEquiv f M
        ((twistedCochainComplexXEquiv m.mem_graded m.twisting
          ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule n a).val x) := by
  rw [directHom_def, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    continuationHom_f_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_hom_f]

/-- **The direct map is natural in the module**: for a morphism `ψ : M ⟶ N` of DG right modules over
`B`, it commutes with the morphisms of twisted complexes induced by `f^* ψ` and by `ψ`. -/
@[reassoc]
theorem directHom_naturality {M N : DGRightModuleCat.{uR, uB, uM} hB} (ψ : M ⟶ N) :
    m.twistedCochainComplexMap _ _ ((DGRightModuleCat.restrictScalars f).map ψ) ≫
        ν.directHom f e N =
      ν.directHom f e M ≫
        mQ.twistedCochainComplexMap M.isDGRightModule N.isDGRightModule ψ := by
  rw [directHom_def, directHom_def,
    TwistingCocycle.twistedCochainComplexIsoOfMapEq_hom_naturality_assoc, Category.assoc]
  exact whisker_eq _ (ν.continuationHom_twistedCochainComplexMap _ _ ψ).symm

/-- **The direct map is a quasi-isomorphism exactly when the continuation map is**: the two differ
by the isomorphism reading the restricted coefficients. -/
theorem quasiIso_directHom_iff (M : DGRightModuleCat.{uR, uB, uM} hB) :
    QuasiIso (ν.directHom f e M) ↔ QuasiIso (ν.continuationHom M.isDGRightModule) := by
  rw [directHom_def, quasiIso_iff_comp_left]

section Restrict

variable [DecidableEq P] [DecidableEq Q]

/-- **The direct map restricts to subcomplexes it never leaves.** If `m` and `m₁` never leave `S`,
`mQ` never leaves `S'`, and `ν x y = 0` for `x ∈ S` and `y ∉ S'`, then the inclusion of the
subcomplex of `S` followed by the direct map of `ν` is the direct map of the restriction of `ν`
followed by the inclusion of the subcomplex of `S'`. -/
@[reassoc]
theorem ofRestrict_continuationHom_comp_directHom (S : Set P) [DecidablePred (· ∈ S)]
    (hS : ∀ x y, x ∈ S → y ∉ S → m.m x y = 0) (hS₁ : ∀ x y, x ∈ S → y ∉ S → m₁.m x y = 0)
    (S' : Set Q) [DecidablePred (· ∈ S')] (hS' : ∀ x y, x ∈ S' → y ∉ S' → mQ.m x y = 0)
    (hν : ∀ x y, x ∈ S → y ∉ S' → ν.ν x y = 0) (M : DGRightModuleCat.{uR, uB, uM} hB) :
    (ofRestrict m hA.map_one_eq_zero S hS).continuationHom
          ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule ≫ ν.directHom f e M =
      (ν.restrictSubcomplex S hS₁ S' hS' hν).directHom f
          (TwistingCocycle.map_restrict_eq f e S _ _) M ≫
        (ofRestrict mQ hB.map_one_eq_zero S' hS').continuationHom M.isDGRightModule := by
  rw [directHom_def, directHom_def,
    ofRestrict_continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom_assoc f e M S hS hS₁,
    ofRestrict_continuationHom_comp hB ν S hS₁ S' hS' hν, Category.assoc]

/-- **The direct map descends to quotient complexes it never enters from outside.** If `m` and `m₁`
never enter `T` from outside, `mQ` never enters `T'` from outside, and `ν x y = 0` for `x ∉ T` and
`y ∈ T'`, then the direct map of `ν` followed by the projection onto the quotient complex of `T'` is
the projection onto the quotient complex of `T` followed by the direct map of the restriction of
`ν`. -/
@[reassoc]
theorem directHom_comp_toRestrict_continuationHom (T : Set P) [DecidablePred (· ∈ T)]
    (hT : ∀ x y, x ∉ T → y ∈ T → m.m x y = 0) (hT₁ : ∀ x y, x ∉ T → y ∈ T → m₁.m x y = 0)
    (T' : Set Q) [DecidablePred (· ∈ T')] (hT' : ∀ x y, x ∉ T' → y ∈ T' → mQ.m x y = 0)
    (hν : ∀ x y, x ∉ T → y ∈ T' → ν.ν x y = 0) (M : DGRightModuleCat.{uR, uB, uM} hB) :
    ν.directHom f e M ≫
        (toRestrict mQ hB.map_one_eq_zero T' hT').continuationHom M.isDGRightModule =
      (toRestrict m hA.map_one_eq_zero T hT).continuationHom
          ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule ≫
        (ν.restrictQuotient T hT₁ T' hT' hν).directHom f
          (TwistingCocycle.map_restrict_eq f e T _ _) M := by
  rw [directHom_def, directHom_def,
    toRestrict_continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom_assoc f e M T hT hT₁,
    toRestrict_continuationHom_comp hB ν _ T hT₁ T' hT' hν, Category.assoc]

end Restrict

end ContinuationCocycle

end TauCeti
