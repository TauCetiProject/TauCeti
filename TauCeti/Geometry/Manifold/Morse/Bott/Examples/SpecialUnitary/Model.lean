/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.SpecialUnitary.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.IndexFiltration
public import TauCeti.AlgebraicTopology.Singular.SpecialUnitary
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
import TauCeti.Algebra.Category.ModuleCat.Basic

/-!
# The finite Bott model of `SU(2) → SU(3) → S⁵`

The height function of `S⁵` pulled back to `SU(3)` along `A ↦ A e₀`
(`TauCeti.specialUnitaryHeight`) is Morse–Bott, with two critical manifolds: the fibres over the
poles `-v` and `v`, copies of `SU(2) ≅ S³`, of negative-normal ranks `0` and `5`
(`TauCeti.SpecialUnitaryThreeComponent.manifoldMorseIndex_specialUnitaryHeight_eq_rank`). This file
computes the Bott complex of this function in the finite model in which the chains on each critical
fibre are replaced by the homology of `S³`: `R × R`, with the vertex in degree `0` and the top cell
in degree `3` (`TauCeti.sphereCellGrading`). It computes the homology of this model, `R` in the
degrees `0`, `3`, `5` and `8`, by collapse for degree reasons; this agrees abstractly with the
singular homology of `SU(3)`.

* **Degree reasons.** For any Bott data on the two fibres with these ranks and chains, every
  boundary and every trajectory correspondence vanishes
  (`TauCeti.BottChainData.pushforward_eq_zero_of_sphereCellGrading_three`): the pushforward from `C`
  to `D` shifts the chain degree by `λ_C - λ_D - 1`, which is `4` from the high fibre to the low
  one, `-6` in the other direction and `-1` from a fibre to itself, and none of these shifts
  carries the cell degrees `0` and `3` to `0` or `3`. So the Bott differential vanishes, whatever
  the trajectories between the fibres
  (`TauCeti.BottChainData.differential_eq_zero_of_sphereCellGrading_three`), and the Bott complex
  of any such data is that of the model `TauCeti.BottChainData.specialUnitaryThree`, which has no
  correspondences (`TauCeti.BottChainData.chainComplexIsoSpecialUnitaryThreeComplex`).
* **Homology.** The Bott complex `TauCeti.BottChainData.specialUnitaryThreeComplex` has zero
  differentials, `R` in the total degrees `0`, `3` (the vertex and the top cell of the low fibre),
  `5` and `8` (those of the high fibre, shifted by its rank), and zero elsewhere. Its homology is
  `R` in these four degrees and zero otherwise
  (`TauCeti.BottChainData.specialUnitaryThreeHomologyEquiv`,
  `TauCeti.BottChainData.isZero_homology_specialUnitaryThreeComplex`). Each total degree carries a
  single cell, so there is no extension problem and no torsion. This is the singular homology of
  `SU(3)` (`TauCeti.BottChainData.specialUnitaryThreeSingularHomologyEquiv`).
* **Spectral sequences.** For the filtration of the model by any values of the two fibres, such as
  the critical values or the ranks, the first page vanishes off the total degrees `0`, `3`, `5` and
  `8` (`TauCeti.BottChainData.isZero_specialUnitaryThree_spectralSequence_page_two_X`). Of two
  consecutive total degrees at most one is among these, so every differential on every page
  vanishes (`TauCeti.BottChainData.specialUnitaryThree_spectralSequence_page_d_eq_zero`) and the
  first page survives to every later page
  (`TauCeti.BottChainData.nonempty_specialUnitaryThree_spectralSequence_page_X_iso`). For the
  index filtration (`TauCeti.BottChainData.specialUnitaryThreeIndexSpectralSequence`), the first
  page has exactly four nonzero entries, each `R`, at the cells: in the homological indexing
  `E¹_(0,0)`, `E¹_(0,3)`, `E¹_(5,0)` and `E¹_(5,3)`, of total degrees `0`, `3`, `5` and `8`
  (`TauCeti.BottChainData.specialUnitaryThreeIndexFirstPageEquiv`,
  `TauCeti.BottChainData.isZero_specialUnitaryThreeIndexSpectralSequence_page_two_X`).

Only the model is constructed here: identifying it with the Bott complex of geometric chains of
the function needs the trajectory spaces between the critical fibres, which this file does not
use. The degree argument shows that these trajectories cannot contribute to the differential. The
comparison with singular homology is defined through the computations of both sides; it is not
induced by a chain map. The ring structure `H^*(SU(3); ℤ) = Λ(x₃, x₅)` is not computed.

## Main definitions

* `TauCeti.SpecialUnitaryThreeComponent`: the two critical fibres, with their ranks.
* `TauCeti.BottChainData.specialUnitaryThree`, `TauCeti.BottChainData.specialUnitaryThreeComplex`:
  the finite model and its Bott complex.
* `TauCeti.BottChainData.specialUnitaryThreeHomologyEquiv`: its homology in the degrees `0`, `3`,
  `5` and `8` is `R`.
* `TauCeti.BottChainData.specialUnitaryThreeSingularHomologyEquiv`: its comparison with the
  singular homology of `SU(3)`.
* `TauCeti.BottChainData.specialUnitaryThreeIndexSpectralSequence`,
  `TauCeti.BottChainData.specialUnitaryThreeIndexFirstPageEquiv`: the index spectral sequence and
  its four nonzero first-page entries.

## Main results

* `TauCeti.BottChainData.pushforward_eq_zero_of_sphereCellGrading_three`,
  `TauCeti.BottChainData.differential_eq_zero_of_sphereCellGrading_three`: the correspondences and
  the Bott differential vanish for degree reasons.
* `TauCeti.BottChainData.isZero_homology_specialUnitaryThreeComplex`: the other homology groups
  vanish.
* `TauCeti.BottChainData.specialUnitaryThree_spectralSequence_page_d_eq_zero`: the spectral
  sequences of the model collapse.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2.4 (the Morse–Bott complex) and §6.4 (its filtrations and
  spectral sequences).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.D (the homology of
  `SU(n)`).
-/

public section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Matrix Metric Set

attribute [local instance] Matrix.l2OpNormedAlgebraReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

/-- **The critical fibres of the height function on `SU(3)`** pulled back from `S⁵` along
`A ↦ A e₀` (`TauCeti.specialUnitaryHeight`): the fibre over the pole `-v`, where the function is
minimal, and the fibre over the pole `v`, where it is maximal. Both are copies of `SU(2) ≅ S³`. -/
inductive SpecialUnitaryThreeComponent
  | lowFiber
  | highFiber
  deriving DecidableEq, Fintype

namespace SpecialUnitaryThreeComponent

/-- The negative-normal ranks `λ_C` of the critical fibres: `0` for the fibre over `-v` and `5`
for the fibre over `v`. -/
abbrev rank : SpecialUnitaryThreeComponent → ℕ
  | lowFiber => 0
  | highFiber => 5

/-- The pole of `S⁵` under each critical fibre: `-v` under the low fibre and `v` under the high
one. -/
noncomputable def pole (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + 2))) 1) :
    SpecialUnitaryThreeComponent → sphere (0 : EuclideanSpace ℂ (Fin (1 + 2))) 1
  | lowFiber => -v
  | highFiber => v

@[simp]
theorem pole_lowFiber (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + 2))) 1) : pole v lowFiber = -v :=
  (rfl)

@[simp]
theorem pole_highFiber (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + 2))) 1) :
    pole v highFiber = v :=
  (rfl)

/-- **The ranks are the Morse indices of the critical fibres.** Along the fibre of `A ↦ A e₀` over
the pole of the component `C`, the Morse index of the height function pulled back to `SU(3)` is
`λ_C`: `0` over `-v` and `5` over `v`. -/
theorem manifoldMorseIndex_specialUnitaryHeight_eq_rank
    (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + 2))) 1) (C : SpecialUnitaryThreeComponent)
    {A : specialUnitaryGroup (Fin (1 + 2)) ℂ}
    (hA : specialUnitarySphereMap 2 A = C.pole v) :
    manifoldMorseIndex (specialUnitaryGroup.model (Fin (1 + 2)) ℂ) (specialUnitaryHeight v) A =
      C.rank := by
  cases C
  · exact manifoldMorseIndex_specialUnitaryHeight_of_eq_neg v hA
  · exact manifoldMorseIndex_specialUnitaryHeight_of_eq_self v hA

end SpecialUnitaryThreeComponent

namespace BottChainData

open SpecialUnitaryThreeComponent

variable {R : Type*} [Ring R]

/-! ### Every correspondence vanishes for degree reasons -/

section DegreeReasons

variable {V E : Type*} [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]
  {B : BottChainData R SpecialUnitaryThreeComponent fun _ ↦ V × E}

/-- **The trajectory correspondences of the `SU(3)` model vanish for degree reasons.** For Bott
data on the two critical fibres of ranks `0` and `5` whose chains are graded like the homology of
`S³`, in degrees `0` and `3`, every pushforward is zero. The pushforward from `C` to `D` shifts the
chain degree by `λ_C - λ_D - 1`, that is by `4` from the high fibre to the low one, by `-6` in the
other direction and by `-1` from a fibre to itself, and none of these shifts carries the degrees
`0` and `3` to `0` or `3`. -/
theorem pushforward_eq_zero_of_sphereCellGrading_three
    (hrank : B.rank = SpecialUnitaryThreeComponent.rank)
    (hpushforward : ∀ C D j, ∀ x ∈ sphereCellGrading R V E 3 j,
      B.pushforward C D x ∈ sphereCellGrading R V E 3 (j + bottDegreeShift B.rank C D))
    (C D : SpecialUnitaryThreeComponent) : B.pushforward C D = 0 := by
  refine eq_zero_of_map_mem_sphereCellGrading (hpushforward C D) ?_ ?_ ?_ ?_ <;>
    cases C <;> cases D <;> simp [bottDegreeShift_def, hrank]

/-- **The Bott differential of the `SU(3)` model vanishes for degree reasons**, whatever the
pushforwards along the trajectories between the two critical fibres. The boundaries vanish too: they
lower the chain degree by one, and the cells of `S³` do not have adjacent degrees. -/
theorem differential_eq_zero_of_sphereCellGrading_three
    (hrank : B.rank = SpecialUnitaryThreeComponent.rank)
    (hboundary : ∀ C j, ∀ x ∈ sphereCellGrading R V E 3 j,
      B.boundary C x ∈ sphereCellGrading R V E 3 (j - 1))
    (hpushforward : ∀ C D j, ∀ x ∈ sphereCellGrading R V E 3 j,
      B.pushforward C D x ∈ sphereCellGrading R V E 3 (j + bottDegreeShift B.rank C D)) :
    B.differential = 0 := by
  have hb (C : SpecialUnitaryThreeComponent) : B.boundary C = 0 :=
    eq_zero_of_map_mem_sphereCellGrading (s := -1)
      (fun j x hx ↦ by simpa only [← sub_eq_add_neg] using hboundary C j x hx)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine LinearMap.ext fun x ↦ funext fun D ↦ ?_
  simp [differential_apply, correspondence_apply, hb,
    pushforward_eq_zero_of_sphereCellGrading_three hrank hpushforward]

end DegreeReasons

/-! ### The model and its Bott complex -/

variable (R) in
/-- **The finite Bott model of the height function on `SU(3)`**, pulled back from `S⁵`. The
components are the two critical fibres, copies of `S³` of negative-normal ranks `0` and `5`. The
chains on each are the homology of `S³`, `R × R` with the vertex in degree `0` and the top cell in
degree `3` (`TauCeti.sphereCellGrading`), with zero boundary, and there are no correspondences: for
any Bott data of this shape they vanish for degree reasons
(`TauCeti.BottChainData.pushforward_eq_zero_of_sphereCellGrading_three`). -/
def specialUnitaryThree : BottChainData R SpecialUnitaryThreeComponent fun _ ↦ R × R :=
  ofBoundary SpecialUnitaryThreeComponent.rank (fun _ ↦ 3) (fun _ ↦ 0)
    fun _ ↦ LinearMap.zero_comp 0

@[simp]
theorem specialUnitaryThree_rank :
    (specialUnitaryThree R).rank = SpecialUnitaryThreeComponent.rank :=
  ofBoundary_rank ..

@[simp]
theorem specialUnitaryThree_dim : (specialUnitaryThree R).dim = fun _ ↦ 3 :=
  ofBoundary_dim ..

@[simp]
theorem specialUnitaryThree_boundary (C : SpecialUnitaryThreeComponent) :
    (specialUnitaryThree R).boundary C = 0 :=
  congrFun (ofBoundary_boundary ..) C

@[simp]
theorem specialUnitaryThree_pushforward (C D : SpecialUnitaryThreeComponent) :
    (specialUnitaryThree R).pushforward C D = 0 :=
  ofBoundary_pushforward ..

/-- The Bott differential of the model vanishes. -/
@[simp]
theorem differential_specialUnitaryThree : (specialUnitaryThree R).differential = 0 :=
  differential_eq_zero_of_sphereCellGrading_three (specialUnitaryThree_rank (R := R)) (by simp)
    (by simp)

/-- The boundaries of the model preserve the grading: they vanish. -/
theorem specialUnitaryThree_boundary_mem (C : SpecialUnitaryThreeComponent) (j : ℤ) (x : R × R)
    (_ : x ∈ sphereCellGrading R R R 3 j) :
    (specialUnitaryThree R).boundary C x ∈ sphereCellGrading R R R 3 (j - 1) := by
  simp

/-- The pushforwards of the model shift the grading by `d_CD`: they vanish. -/
theorem specialUnitaryThree_pushforward_mem (C D : SpecialUnitaryThreeComponent) (j : ℤ)
    (x : R × R) (_ : x ∈ sphereCellGrading R R R 3 j) :
    (specialUnitaryThree R).pushforward C D x ∈
      sphereCellGrading R R R 3 (j + bottDegreeShift (specialUnitaryThree R).rank C D) := by
  simp

variable (R) in
/-- The chains of the model of total degree `k`, a submodule of the chains on the two fibres. -/
abbrev specialUnitaryThreeChains (k : ℤ) : Submodule R (SpecialUnitaryThreeComponent → R × R) :=
  (specialUnitaryThree R).totalDegree (fun _ ↦ sphereCellGrading R R R 3) k

/-- **The cells of the model and their total degrees.** A chain of the model has total degree `k`
exactly when its coefficients vanish on the vertex, respectively the top cell, of the low fibre
unless `k = 0`, respectively `k = 3`, and on those of the high fibre, shifted by the rank `5`,
unless `k = 5`, respectively `k = 8`. -/
theorem mem_specialUnitaryThreeChains_iff {k : ℤ} {x : SpecialUnitaryThreeComponent → R × R} :
    x ∈ specialUnitaryThreeChains R k ↔
      (k ≠ 0 → (x lowFiber).1 = 0) ∧ (k ≠ 3 → (x lowFiber).2 = 0) ∧
        (k ≠ 5 → (x highFiber).1 = 0) ∧ (k ≠ 8 → (x highFiber).2 = 0) := by
  simp only [mem_totalDegree_iff, mem_sphereCellGrading_iff, specialUnitaryThree_rank]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := h lowFiber
    obtain ⟨h₃, h₄⟩ := h highFiber
    exact ⟨fun hk ↦ h₁ (by simpa using hk), fun hk ↦ h₂ (by simp; omega),
      fun hk ↦ h₃ (by simp; omega), fun hk ↦ h₄ (by simp; omega)⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩ (_ | _)
    · exact ⟨fun hk ↦ h₁ (by simpa using hk), fun hk ↦ h₂ (by simp at hk; omega)⟩
    · exact ⟨fun hk ↦ h₃ (by simp at hk; omega), fun hk ↦ h₄ (by simp at hk; omega)⟩

/-- The chains of the model of total degree `k ∉ {0, 3, 5, 8}` vanish. -/
theorem eq_zero_of_mem_specialUnitaryThreeChains {k : ℤ} (h₀ : k ≠ 0) (h₃ : k ≠ 3) (h₅ : k ≠ 5)
    (h₈ : k ≠ 8) {x : SpecialUnitaryThreeComponent → R × R}
    (hx : x ∈ specialUnitaryThreeChains R k) : x = 0 := by
  obtain ⟨h₁, h₂, h₃', h₄⟩ := mem_specialUnitaryThreeChains_iff.1 hx
  funext C
  cases C
  · exact Prod.ext (h₁ h₀) (h₂ h₃)
  · exact Prod.ext (h₃' h₅) (h₄ h₈)

variable (R) in
/-- **The Bott complex of the model**: `R` in each of the total degrees `0`, `3` (the vertex and
the top cell of the low fibre), `5` and `8` (those of the high fibre), and zero elsewhere. Its
term of degree `k` is `ModuleCat.of R (specialUnitaryThreeChains R k)`
(`TauCeti.BottChainData.specialUnitaryThreeComplex_X`). -/
@[expose] noncomputable def specialUnitaryThreeComplex : ChainComplex (ModuleCat R) ℤ :=
  (specialUnitaryThree R).chainComplex (S := fun _ ↦ sphereCellGrading R R R 3)
    specialUnitaryThree_boundary_mem specialUnitaryThree_pushforward_mem

/-- The term of degree `k` of the Bott complex of the model is the module of chains of total
degree `k`. -/
@[simp]
theorem specialUnitaryThreeComplex_X (k : ℤ) :
    (specialUnitaryThreeComplex R).X k = ModuleCat.of R (specialUnitaryThreeChains R k) :=
  (rfl)

/-- **The differentials of the Bott complex of the model vanish.** -/
@[simp]
theorem specialUnitaryThreeComplex_d (i j : ℤ) : (specialUnitaryThreeComplex R).d i j = 0 := by
  by_cases hij : i = j + 1
  · ext x : 2
    refine Subtype.ext ((chainComplex_d_apply_of_eq_add_one (specialUnitaryThree R) _ _ hij x).trans
      ?_)
    rw [differential_specialUnitaryThree, LinearMap.zero_apply]
    exact (ZeroMemClass.coe_zero (specialUnitaryThreeChains R j)).symm
  · exact (specialUnitaryThreeComplex R).shape _ _ (by simp only [ComplexShape.down_Rel]; omega)

/-- **Any Bott data of the shape of the model has the Bott complex of the model.** Bott data on the
two critical fibres of ranks `0` and `5`, with chains `R × R` graded like the homology of `S³`,
has the same chains as the model in every total degree, and the same Bott differential, zero for
degree reasons; so its Bott complex is that of the model, by the identity on chains
(`TauCeti.BottChainData.chainComplexIsoSpecialUnitaryThreeComplex_hom_f_apply`). -/
noncomputable def chainComplexIsoSpecialUnitaryThreeComplex
    (B : BottChainData R SpecialUnitaryThreeComponent fun _ ↦ R × R)
    (hrank : B.rank = SpecialUnitaryThreeComponent.rank)
    (hboundary : ∀ C j, ∀ x ∈ sphereCellGrading R R R 3 j,
      B.boundary C x ∈ sphereCellGrading R R R 3 (j - 1))
    (hpushforward : ∀ C D j, ∀ x ∈ sphereCellGrading R R R 3 j,
      B.pushforward C D x ∈ sphereCellGrading R R R 3 (j + bottDegreeShift B.rank C D)) :
    B.chainComplex hboundary hpushforward ≅ specialUnitaryThreeComplex R :=
  B.chainComplexIsoOfLinearEquiv (specialUnitaryThree R) hboundary hpushforward (by simp)
    (by simp) (LinearEquiv.refl R _) (fun k ↦ by ext; simp [mem_totalDegree_iff, hrank])
    (fun x ↦ by simp [differential_eq_zero_of_sphereCellGrading_three hrank hboundary hpushforward])

/-- The isomorphism `TauCeti.BottChainData.chainComplexIsoSpecialUnitaryThreeComplex` is the
identity on chains. -/
@[simp]
theorem chainComplexIsoSpecialUnitaryThreeComplex_hom_f_apply
    (B : BottChainData R SpecialUnitaryThreeComponent fun _ ↦ R × R)
    (hrank : B.rank = SpecialUnitaryThreeComponent.rank)
    (hboundary : ∀ C j, ∀ x ∈ sphereCellGrading R R R 3 j,
      B.boundary C x ∈ sphereCellGrading R R R 3 (j - 1))
    (hpushforward : ∀ C D j, ∀ x ∈ sphereCellGrading R R R 3 j,
      B.pushforward C D x ∈ sphereCellGrading R R R 3 (j + bottDegreeShift B.rank C D))
    (k : ℤ) (x : B.totalDegree (fun _ ↦ sphereCellGrading R R R 3) k) :
    (((chainComplexIsoSpecialUnitaryThreeComplex B hrank hboundary hpushforward).hom.f k).hom x :
      specialUnitaryThreeChains R k).val = x.val :=
  B.chainComplexIsoOfLinearEquiv_hom_f_apply (specialUnitaryThree R) hboundary hpushforward _ _ _ _
    _ k x

/-- The inverse of `TauCeti.BottChainData.chainComplexIsoSpecialUnitaryThreeComplex` is the
identity on chains. -/
@[simp]
theorem chainComplexIsoSpecialUnitaryThreeComplex_inv_f_apply
    (B : BottChainData R SpecialUnitaryThreeComponent fun _ ↦ R × R)
    (hrank : B.rank = SpecialUnitaryThreeComponent.rank)
    (hboundary : ∀ C j, ∀ x ∈ sphereCellGrading R R R 3 j,
      B.boundary C x ∈ sphereCellGrading R R R 3 (j - 1))
    (hpushforward : ∀ C D j, ∀ x ∈ sphereCellGrading R R R 3 j,
      B.pushforward C D x ∈ sphereCellGrading R R R 3 (j + bottDegreeShift B.rank C D))
    (k : ℤ) (x : specialUnitaryThreeChains R k) :
    (((chainComplexIsoSpecialUnitaryThreeComplex B hrank hboundary hpushforward).inv.f k).hom x :
      B.totalDegree (fun _ ↦ sphereCellGrading R R R 3) k).val = x.val :=
  B.chainComplexIsoOfLinearEquiv_inv_f_apply (specialUnitaryThree R) hboundary hpushforward _ _ _ _
    _ k x

/-! ### Homology -/

variable (R) in
/-- **The chains of the model in the total degrees `0`, `3`, `5` and `8` are `R`**: each of these
degrees carries a single cell, and a chain corresponds to its coefficient on that cell, the sum of
its four coefficients. -/
noncomputable def specialUnitaryThreeChainsEquiv {k : ℤ} (hk : k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 8) :
    (specialUnitaryThreeComplex R).X k ≃ₗ[R] R where
  toFun x := ((x : specialUnitaryThreeChains R k).val lowFiber).1 +
    ((x : specialUnitaryThreeChains R k).val lowFiber).2 +
    ((x : specialUnitaryThreeChains R k).val highFiber).1 +
    ((x : specialUnitaryThreeChains R k).val highFiber).2
  -- The terms of the Bott complex are the chains of each total degree by definition, so sums and
  -- multiples in the term are sums and multiples of chains.
  map_add' x y := by
    have h : ((x + y : (specialUnitaryThreeComplex R).X k) : specialUnitaryThreeChains R k).val =
        (x : specialUnitaryThreeChains R k).val + (y : specialUnitaryThreeChains R k).val :=
      rfl
    simp only [h, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    abel
  map_smul' r x := by
    have h : ((r • x : (specialUnitaryThreeComplex R).X k) : specialUnitaryThreeChains R k).val =
        r • (x : specialUnitaryThreeChains R k).val :=
      rfl
    simp only [h, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
      mul_add]
  invFun r := (⟨fun C ↦ (if (C.rank : ℤ) = k then r else 0, if (C.rank : ℤ) + 3 = k then r else 0),
    mem_specialUnitaryThreeChains_iff.2 (by
      dsimp only [SpecialUnitaryThreeComponent.rank]
      split_ifs <;> simp <;> omega)⟩ : specialUnitaryThreeChains R k)
  left_inv x := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ :=
      mem_specialUnitaryThreeChains_iff.1 (x : specialUnitaryThreeChains R k).property
    refine Subtype.ext (funext fun C ↦ ?_)
    rcases hk with rfl | rfl | rfl | rfl <;> cases C <;> refine Prod.ext ?_ ?_ <;> simp_all
  right_inv r := by
    rcases hk with rfl | rfl | rfl | rfl <;> simp

@[simp]
theorem specialUnitaryThreeChainsEquiv_apply {k : ℤ} (hk : k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 8)
    (x : (specialUnitaryThreeComplex R).X k) :
    specialUnitaryThreeChainsEquiv R hk x =
      ((x : specialUnitaryThreeChains R k).val lowFiber).1 +
        ((x : specialUnitaryThreeChains R k).val lowFiber).2 +
        ((x : specialUnitaryThreeChains R k).val highFiber).1 +
        ((x : specialUnitaryThreeChains R k).val highFiber).2 :=
  (rfl)

/-- The chain of total degree `k ∈ {0, 3, 5, 8}` with coefficient `r` is `r` on the cell of
degree `k` and zero on the other cells. -/
@[simp]
theorem coe_specialUnitaryThreeChainsEquiv_symm_apply {k : ℤ}
    (hk : k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 8) (r : R) (C : SpecialUnitaryThreeComponent) :
    ((specialUnitaryThreeChainsEquiv R hk).symm r : specialUnitaryThreeChains R k).val C =
      (if (C.rank : ℤ) = k then r else 0, if (C.rank : ℤ) + 3 = k then r else 0) :=
  (rfl)

variable (R) in
/-- **The homology of the model is `R` in the total degrees `0`, `3`, `5` and `8`**: the
differentials vanish, so every chain is a cycle and only zero is a boundary
(`HomologicalComplex.XIsoHomologyOfDEqZero`), and the class of a chain corresponds to its
coefficient on the cell of its degree
(`TauCeti.BottChainData.specialUnitaryThreeHomologyEquiv_homologyπ`). -/
noncomputable def specialUnitaryThreeHomologyEquiv {k : ℤ} (hk : k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 8) :
    (specialUnitaryThreeComplex R).homology k ≃ₗ[R] R :=
  ((specialUnitaryThreeComplex R).XIsoHomologyOfDEqZero k (by simp)
    (by simp)).symm.toLinearEquiv ≪≫ₗ specialUnitaryThreeChainsEquiv R hk

/-- The class of a cycle of total degree `k ∈ {0, 3, 5, 8}` in `H_k = R` is its coefficient on the
cell of degree `k`. -/
@[simp]
theorem specialUnitaryThreeHomologyEquiv_homologyπ {k : ℤ} (hk : k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 8)
    (y : (specialUnitaryThreeComplex R).cycles k) :
    specialUnitaryThreeHomologyEquiv R hk (((specialUnitaryThreeComplex R).homologyπ k).hom y) =
      specialUnitaryThreeChainsEquiv R hk (((specialUnitaryThreeComplex R).iCycles k).hom y) := by
  -- The class of `y` is the image of the chain `iCycles y` under `XIsoHomologyOfDEqZero`.
  rw [specialUnitaryThreeHomologyEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    Iso.symm_hom, ← HomologicalComplex.iCycles_XIsoHomologyOfDEqZero_hom _ k (by simp) (by simp),
    ModuleCat.hom_comp, LinearMap.comp_apply, Iso.hom_inv_id_apply]

/-- **The other homology groups of the model vanish.** -/
theorem isZero_homology_specialUnitaryThreeComplex {k : ℤ} (h₀ : k ≠ 0) (h₃ : k ≠ 3) (h₅ : k ≠ 5)
    (h₈ : k ≠ 8) : IsZero ((specialUnitaryThreeComplex R).homology k) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (ModuleCat.isZero_of_forall_mem_eq_zero
    fun _ ↦ eq_zero_of_mem_specialUnitaryThreeChains h₀ h₃ h₅ h₈)

/-- **The model has the homology of `SU(3)`**: in every degree `k`, the homology of the Bott
complex of the model is isomorphic to the singular homology `H_k(SU(3); R)`. Both are `R` in the
degrees `0`, `3`, `5` and `8` and zero otherwise; in those four degrees the isomorphism is
`TauCeti.BottChainData.specialUnitaryThreeHomologyEquiv` followed by the inverse of
`TauCeti.singularHomologySpecialUnitaryGroupThreeIso`
(`TauCeti.BottChainData.specialUnitaryThreeSingularHomologyEquiv_apply`). The isomorphisms are not
induced by chain maps between the model and singular chains. -/
noncomputable def specialUnitaryThreeSingularHomologyEquiv (R : Type) [Ring R] (k : ℕ) :
    (specialUnitaryThreeComplex R).homology k ≃ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj
        (_root_.TopCat.of (specialUnitaryGroup (Fin 3) ℂ)) :=
  if hk : k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 8 then
    specialUnitaryThreeHomologyEquiv R (k := k) (by exact_mod_cast hk) ≪≫ₗ
      (singularHomologySpecialUnitaryGroupThreeIso R hk).toLinearEquiv.symm
  else
    have h₀ : k ≠ 0 := fun h ↦ hk (Or.inl h)
    have h₃ : k ≠ 3 := fun h ↦ hk (Or.inr (Or.inl h))
    have h₅ : k ≠ 5 := fun h ↦ hk (Or.inr (Or.inr (Or.inl h)))
    have h₈ : k ≠ 8 := fun h ↦ hk (Or.inr (Or.inr (Or.inr h)))
    ((isZero_homology_specialUnitaryThreeComplex (by exact_mod_cast h₀) (by exact_mod_cast h₃)
      (by exact_mod_cast h₅) (by exact_mod_cast h₈)).iso
        (isZero_singularHomology_specialUnitaryGroup_three R h₀ h₃ h₅ h₈)).toLinearEquiv

/-- In the degrees `k ∈ {0, 3, 5, 8}`, the comparison with singular homology is
`TauCeti.BottChainData.specialUnitaryThreeHomologyEquiv` followed by the inverse of
`TauCeti.singularHomologySpecialUnitaryGroupThreeIso`. -/
theorem specialUnitaryThreeSingularHomologyEquiv_apply (R : Type) [Ring R] {k : ℕ}
    (hk : k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 8) (x : (specialUnitaryThreeComplex R).homology k) :
    specialUnitaryThreeSingularHomologyEquiv R k x =
      (singularHomologySpecialUnitaryGroupThreeIso R hk).inv.hom
        (specialUnitaryThreeHomologyEquiv R (k := k) (by exact_mod_cast hk) x) := by
  simp only [specialUnitaryThreeSingularHomologyEquiv, hk, ↓reduceDIte]
  rfl

/-! ### The spectral sequences collapse -/

section SpectralSequence

variable (v : SpecialUnitaryThreeComponent → ℝ)
  (hv : ∀ C D, v C ≤ v D → (specialUnitaryThree R).pushforward C D = 0) {a : ℤ → ℝ}
  (ha : Monotone a)

/-- **The first page of a filtration of the model vanishes off the total degrees `0`, `3`, `5`
and `8`.** This holds for the spectral sequence of the filtration by any values of the two fibres
and any cut values, among them the critical-value and the index filtrations. -/
theorem isZero_specialUnitaryThree_spectralSequence_page_two_X (pq : ℤ × ℤ)
    (h₀ : pq.1 + pq.2 ≠ 0) (h₃ : pq.1 + pq.2 ≠ -3) (h₅ : pq.1 + pq.2 ≠ -5)
    (h₈ : pq.1 + pq.2 ≠ -8) :
    IsZero ((((specialUnitaryThree R).spectralSequence v hv
      (S := fun _ ↦ sphereCellGrading R R R 3) specialUnitaryThree_boundary_mem
      specialUnitaryThree_pushforward_mem ha).page 2).X pq) :=
  isZero_spectralSequence_page_two_X_of_forall_eq_zero _ _ _ _ _ _ pq (-(pq.1 + pq.2)) (by ring)
    fun _ hx ↦ eq_zero_of_mem_specialUnitaryThreeChains (by omega) (by omega) (by omega)
      (by omega) hx

/-- **Of two consecutive total degrees at most one is among `0`, `3`, `5` and `8`**, so at one of
any two positions whose total degrees differ by one, the first page of a filtration of the model
vanishes. -/
theorem isZero_specialUnitaryThree_spectralSequence_page_two_X_or_isZero (pq pq' : ℤ × ℤ)
    (h : pq.1 + pq.2 + 1 = pq'.1 + pq'.2) :
    IsZero ((((specialUnitaryThree R).spectralSequence v hv
      (S := fun _ ↦ sphereCellGrading R R R 3) specialUnitaryThree_boundary_mem
      specialUnitaryThree_pushforward_mem ha).page 2).X pq) ∨
    IsZero ((((specialUnitaryThree R).spectralSequence v hv
      (S := fun _ ↦ sphereCellGrading R R R 3) specialUnitaryThree_boundary_mem
      specialUnitaryThree_pushforward_mem ha).page 2).X pq') := by
  by_cases h' : pq.1 + pq.2 = 0 ∨ pq.1 + pq.2 = -3 ∨ pq.1 + pq.2 = -5 ∨ pq.1 + pq.2 = -8
  · exact Or.inr (isZero_specialUnitaryThree_spectralSequence_page_two_X v hv ha pq'
      (by omega) (by omega) (by omega) (by omega))
  · exact Or.inl (isZero_specialUnitaryThree_spectralSequence_page_two_X v hv ha pq
      (by omega) (by omega) (by omega) (by omega))

/-- **The spectral sequences of the model collapse.** Every differential on every page of the
spectral sequence of a filtration of the model vanishes: it raises the total degree by one in the
cohomological indexing, and of two consecutive total degrees at most one is among `0`, `3`, `5`
and `8`, so its source or its target is zero. -/
theorem specialUnitaryThree_spectralSequence_page_d_eq_zero (r : ℤ) (hr : 2 ≤ r)
    (pq pq' : ℤ × ℤ) :
    (((specialUnitaryThree R).spectralSequence v hv
      (S := fun _ ↦ sphereCellGrading R R R 3) specialUnitaryThree_boundary_mem
      specialUnitaryThree_pushforward_mem ha).page r hr).d pq pq' = 0 :=
  SpectralSequence.page_d_eq_zero_of_isZero_or_isZero _
    (isZero_specialUnitaryThree_spectralSequence_page_two_X_or_isZero v hv ha) r hr pq pq'

/-- **The first page of a filtration of the model survives to every later page**: at every
position, the object on the page `r ≥ 2` is isomorphic to the object on the first page. -/
theorem nonempty_specialUnitaryThree_spectralSequence_page_X_iso (r : ℤ) (hr : 2 ≤ r)
    (pq : ℤ × ℤ) :
    Nonempty ((((specialUnitaryThree R).spectralSequence v hv
      (S := fun _ ↦ sphereCellGrading R R R 3) specialUnitaryThree_boundary_mem
      specialUnitaryThree_pushforward_mem ha).page r hr).X pq ≅
        (((specialUnitaryThree R).spectralSequence v hv
          (S := fun _ ↦ sphereCellGrading R R R 3) specialUnitaryThree_boundary_mem
      specialUnitaryThree_pushforward_mem ha).page 2).X pq) :=
  SpectralSequence.nonempty_page_X_iso_page_two_X_of_isZero_or_isZero _ (fun pq' h ↦ h.elim
    (isZero_specialUnitaryThree_spectralSequence_page_two_X_or_isZero v hv ha pq pq')
    fun h ↦ (isZero_specialUnitaryThree_spectralSequence_page_two_X_or_isZero v hv ha pq' pq
      h).symm) r hr

end SpectralSequence

/-! ### The index spectral sequence -/

section Index

variable (R) in
/-- **The index spectral sequence of the model**: the spectral sequence of the filtration by the
negative-normal rank (`TauCeti.BottChainData.indexSpectralSequence`), whose two bands are the low
fibre, of rank `0`, and the high fibre, of rank `5`. In the cohomological indexing the object at
`(p, q)` lies in the band of rank `q + 1` and total degree `-(p + q)`. -/
noncomputable abbrev specialUnitaryThreeIndexSpectralSequence :=
  (specialUnitaryThree R).indexSpectralSequence (S := fun _ ↦ sphereCellGrading R R R 3)
    specialUnitaryThree_boundary_mem specialUnitaryThree_pushforward_mem
    fun C D _ ↦ specialUnitaryThree_pushforward C D

/-- On a set `p` of components consisting of those of rank `q + 1`, a chain of total degree `n`
vanishes on the components of other ranks, and on a component of rank `q + 1` it has chain degree
`n - λ_C`. -/
private theorem mem_specialUnitaryThree_restrict_totalDegree_iff
    {p : SpecialUnitaryThreeComponent → Prop} [DecidablePred p]
    {hp : ∀ C E D, p C → p D → ¬p E →
      (specialUnitaryThree R).pushforward E D ∘ₗ (specialUnitaryThree R).pushforward C E = 0}
    {q n : ℤ} (hpq : ∀ C, p C ↔ ((specialUnitaryThree R).rank C : ℤ) = q + 1)
    {x : SpecialUnitaryThreeComponent → R × R} :
    x ∈ ((specialUnitaryThree R).restrict p hp).totalDegree
        (restrictGrading p fun _ ↦ sphereCellGrading R R R 3) n ↔
      ∀ C : SpecialUnitaryThreeComponent, ((C.rank : ℤ) = q + 1 →
        x C ∈ sphereCellGrading R R R 3 (n - C.rank)) ∧ ((C.rank : ℤ) ≠ q + 1 → x C = 0) := by
  rw [specialUnitaryThree_rank] at hpq
  rw [mem_totalDegree_iff]
  refine forall_congr' fun C ↦ ?_
  rw [restrict_rank, specialUnitaryThree_rank]
  by_cases hC : p C
  · simp [hC, (hpq C).1 hC]
  · have hC' : (C.rank : ℤ) ≠ q + 1 := fun h ↦ hC ((hpq C).2 h)
    simp [hC, hC']

/-- **In the total degree of a cell, the band of the index filtration holding it carries all the
chains**: the low fibre, of rank `0`, carries the total degrees `0` and `3`, and the high fibre, of
rank `5`, the total degrees `5` and `8`. Here `p` is the set of components of rank `q + 1`. -/
private theorem specialUnitaryThree_restrict_totalDegree_eq
    {p : SpecialUnitaryThreeComponent → Prop} [DecidablePred p]
    {hp : ∀ C E D, p C → p D → ¬p E →
      (specialUnitaryThree R).pushforward E D ∘ₗ (specialUnitaryThree R).pushforward C E = 0}
    {q n : ℤ} (hpq : ∀ C, p C ↔ ((specialUnitaryThree R).rank C : ℤ) = q + 1)
    (hq : (q = -1 ∧ (n = 0 ∨ n = 3)) ∨ (q = 4 ∧ (n = 5 ∨ n = 8))) :
    ((specialUnitaryThree R).restrict p hp).totalDegree
        (restrictGrading p fun _ ↦ sphereCellGrading R R R 3) n =
      specialUnitaryThreeChains R n := by
  ext x
  rw [mem_specialUnitaryThree_restrict_totalDegree_iff hpq, mem_specialUnitaryThreeChains_iff]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := h lowFiber
    obtain ⟨h₃, h₄⟩ := h highFiber
    rcases hq with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      simp_all [mem_sphereCellGrading_iff]
  · rintro ⟨h₁, h₂, h₃, h₄⟩ (_ | _) <;>
      rcases hq with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      simp_all [mem_sphereCellGrading_iff, Prod.ext_iff]

variable (R) in
/-- **The four nonzero entries of the first page of the index spectral sequence are `R`.** At
`(p, q)` with `p + q = -n`, the first page is `R` when `q = -1` and `n ∈ {0, 3}`, the vertex and
the top cell of the low fibre, and when `q = 4` and `n ∈ {5, 8}`, those of the high fibre: in the
homological indexing `E¹_(0,0)`, `E¹_(0,3)`, `E¹_(5,0)` and `E¹_(5,3)`. A chain corresponds to
its coefficient on the cell (`TauCeti.BottChainData.specialUnitaryThreeIndexFirstPageEquiv_apply`).
-/
noncomputable def specialUnitaryThreeIndexFirstPageEquiv (pq : ℤ × ℤ) {n : ℤ}
    (hn : pq.1 + pq.2 = -n) (hq : (pq.2 = -1 ∧ (n = 0 ∨ n = 3)) ∨ (pq.2 = 4 ∧ (n = 5 ∨ n = 8))) :
    ((specialUnitaryThreeIndexSpectralSequence R).page 2).X pq ≃ₗ[R] R :=
  ((specialUnitaryThree R).indexSpectralSequenceFirstPageXIsoX _ _ _ specialUnitaryThree_boundary
      pq n hn).toLinearEquiv ≪≫ₗ
    LinearEquiv.ofEq _ (specialUnitaryThreeChains R n)
      (specialUnitaryThree_restrict_totalDegree_eq
        (p := fun C ↦ ((specialUnitaryThree R).rank C : ℝ) ∈ Ioc (pq.2 : ℝ) ((pq.2 + 1 : ℤ) : ℝ))
        ((specialUnitaryThree R).natCast_rank_mem_indexBand_iff · pq.2) hq) ≪≫ₗ
    specialUnitaryThreeChainsEquiv R (k := n) (by omega)

/-- An entry of the first page of the index spectral sequence at a cell corresponds to the
coefficient, on that cell, of the chain of the band it comes from
(`TauCeti.BottChainData.indexSpectralSequenceFirstPageXIsoX`): the sum of the four coefficients of
the chain, all but one of which vanish. -/
theorem specialUnitaryThreeIndexFirstPageEquiv_apply (pq : ℤ × ℤ) {n : ℤ}
    (hn : pq.1 + pq.2 = -n) (hq : (pq.2 = -1 ∧ (n = 0 ∨ n = 3)) ∨ (pq.2 = 4 ∧ (n = 5 ∨ n = 8)))
    (y : ((specialUnitaryThree R).complexOn (fun C ↦ ((specialUnitaryThree R).rank C : ℝ))
      ((specialUnitaryThree R).pushforward_eq_zero_of_natCast_rank_le
        fun C D _ ↦ specialUnitaryThree_pushforward C D)
      specialUnitaryThree_boundary_mem specialUnitaryThree_pushforward_mem
      (Ioc (pq.2 : ℝ) ((pq.2 + 1 : ℤ) : ℝ))).X n) :
    specialUnitaryThreeIndexFirstPageEquiv R pq hn hq
        (((specialUnitaryThree R).indexSpectralSequenceFirstPageXIsoX _ _ _
          specialUnitaryThree_boundary pq n hn).inv.hom y) =
      (y.val lowFiber).1 + (y.val lowFiber).2 + (y.val highFiber).1 + (y.val highFiber).2 := by
  -- `LinearEquiv.ofEq` keeps the underlying chain, whose coefficients the last step adds up.
  exact congrArg (fun z ↦ (z.val lowFiber).1 + (z.val lowFiber).2 +
    (z.val highFiber).1 + (z.val highFiber).2) (Iso.inv_hom_id_apply _ y)

/-- **The other entries of the first page of the index spectral sequence vanish.** -/
theorem isZero_specialUnitaryThreeIndexSpectralSequence_page_two_X (pq : ℤ × ℤ) {n : ℤ}
    (hn : pq.1 + pq.2 = -n)
    (hq : ¬((pq.2 = -1 ∧ (n = 0 ∨ n = 3)) ∨ (pq.2 = 4 ∧ (n = 5 ∨ n = 8)))) :
    IsZero (((specialUnitaryThreeIndexSpectralSequence R).page 2).X pq) := by
  refine IsZero.of_iso ?_ ((specialUnitaryThree R).indexSpectralSequenceFirstPageXIsoX _ _ _
    specialUnitaryThree_boundary pq n hn)
  -- No cell of total degree `n` lies in the band of rank `pq.2 + 1`.
  have h₀ (z : SpecialUnitaryThreeComponent → R × R)
      (hz : ∀ C : SpecialUnitaryThreeComponent, ((C.rank : ℤ) = pq.2 + 1 →
        z C ∈ sphereCellGrading R R R 3 (n - C.rank)) ∧ ((C.rank : ℤ) ≠ pq.2 + 1 → z C = 0)) :
      z = 0 := by
    funext C
    obtain ⟨h₁, h₂⟩ := hz C
    by_cases hC : (C.rank : ℤ) = pq.2 + 1
    · obtain ⟨h₃, h₄⟩ := mem_sphereCellGrading_iff.1 (h₁ hC)
      refine Prod.ext (h₃ ?_) (h₄ ?_) <;> cases C <;> simp at hC ⊢ <;> omega
    · exact h₂ hC
  exact ModuleCat.isZero_of_forall_mem_eq_zero fun z hz ↦ h₀ z
    ((mem_specialUnitaryThree_restrict_totalDegree_iff
      ((specialUnitaryThree R).natCast_rank_mem_indexBand_iff · pq.2)).1 hz)

end Index

end BottChainData

end TauCeti
