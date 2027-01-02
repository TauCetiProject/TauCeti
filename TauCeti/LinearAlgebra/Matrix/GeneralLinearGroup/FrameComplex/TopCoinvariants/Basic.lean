/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.GeneralPosition
public import Mathlib.RepresentationTheory.Coinvariants
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.RepresentationTheory.OfMulAction.Coinvariants

/-!
# The coinvariants of the top homology of the complex of frames

If a ring `R` satisfies the rank condition (`RankCondition`), for instance if it is commutative and
nontrivial, the augmented complex of unimodular frames of `Rⁿ`, with `GL_n(R)` acting, ends in
degree `n`, and if `R` is semilocal, the complex is exact in degrees `< n`
(`TauCeti.frameSystem_chainComplex_exactAt_of_lt`). This file studies the homology in degree `n`,
the top homology `TauCeti.topFrameHomology k R n`, and its coinvariants
`TauCeti.topFrameCoinvariants k R n`, for which Suslin writes `Sₙ(R)` when `k = ℤ`. When `k` and
`R` lie in the same universe, Mathlib's `groupHomology.H0Iso` identifies the coinvariants with the
zeroth homology `H₀(GL_n(R), -)`. These two objects and the generation of the top homology by tuples
in general position (`TauCeti.topFrameBoundary_surjective`) are stated over an arbitrary ring, and
the description of the top homology by cycles over rings satisfying the rank condition.

From here on let `R` be commutative. The faces of an `(n + 1)`-tuple in general position are frames,
and their alternating sum is a cycle of the complex of frames. The class `⟨a₁, …, aₙ⟩`,
`TauCeti.topFrameClass k a`, is that of the cycle of `(e₁, …, eₙ, ∑ aᵢ eᵢ)`. The classes satisfy
Suslin's exchange relation

`⟨l₁ a₁, …, lₙ aₙ⟩ - ⟨a₁, …, aₙ⟩ = ∑ᵢ (-1) ^ (n + i) ⟨a₁ (l₁ - lᵢ), …, aₙ (lₙ - lᵢ), lᵢ⟩`,

where the `i`-th entry `aᵢ (lᵢ - lᵢ)` is omitted from the `i`-th term, whenever the `lᵢ` and their
differences are units. If tuples in general position have common extensions
(`TauCeti.HasGeneralPositionVector`), for instance over an infinite field, or over any ring when
`n ≤ 1`, the classes generate the coinvariants, and if `R` is nontrivial these are all the
relations: the complex of tuples in general position is exact and continues the complex of frames,
so its terms in degrees `n + 1` and `n + 2` present the top homology, and taking coinvariants is
right exact.

## Main definitions

* `TauCeti.topFrameHomology k R n`: the degree-`n` homology of the complex of frames of `Rⁿ`, as a
  representation of `GL_n(R)`.
* `TauCeti.topFrameHomologyι k R n`: the inclusion of the top homology in the chains, for `R`
  satisfying the rank condition.
* `TauCeti.topFrameBoundary k R n`: the map sending an `(n + 1)`-tuple in general position to the
  class of the alternating sum of its faces.
* `TauCeti.topFrameCoinvariants k R n`: the coinvariants of the top homology.
* `TauCeti.topFrameClass k a`: the class `⟨a₁, …, aₙ⟩`.
* `TauCeti.topFrameCoinvariantsLift f hf`: the linear map out of the coinvariants sending `⟨a⟩` to
  `f a`, for a function `f` which satisfies the exchange relation, if `R` is nontrivial and tuples
  in general position have common extensions.
* `TauCeti.topFrameCoinvariantsZeroEquiv`, `TauCeti.topFrameCoinvariantsOneEquiv`: the
  coinvariants are `k` for `n = 0` and nontrivial `R`, and `Rˣ` written additively for `n = 1` and
  `k = ℤ`.

## Main results

* `TauCeti.topFrameClass_mul_sub_topFrameClass`: the exchange relation, over every commutative ring.
* `TauCeti.homologyπ_comp_topFrameHomologyι`: `TauCeti.topFrameHomologyι` sends the class of a cycle
  to the cycle.
* `TauCeti.topFrameHomologyι_topFrameBoundary_single`: for `R` satisfying the rank condition, the
  class of a tuple in general position is that of the alternating sum of its faces.
* `TauCeti.exact_topFrameHomologyι_d`: for `R` satisfying the rank condition and `n ≠ 0`, the top
  homology is the group of cycles; for `n = 0` it consists of all chains
  (`TauCeti.isIso_topFrameHomologyι_zero`).
* `TauCeti.mem_range_topFrameHomologyι_iff`: for all `n` at once, the top homology consists of the
  chains whose chain on words of columns has no boundary.
* `TauCeti.topFrameBoundary_surjective`, `TauCeti.exact_d_topFrameBoundary`: the presentation of the
  top homology by tuples in general position, if these have common extensions and, for the
  relations, `R` satisfies the rank condition.
* `TauCeti.mk_eq_sum_smul_topFrameClass`: the class of a cycle `∑ cᵢ Aᵢ` in the coinvariants is
  `(-1)ⁿ ∑ cᵢ ⟨aᵢ⟩`, for `aᵢ` the coordinates in the basis `Aᵢ` of a vector independent of `i`, if
  these are units. Every class comes from such a cycle, if tuples in general position have common
  extensions (`TauCeti.exists_mk_eq_and_forall_mulVec_eq`).
* `TauCeti.span_range_topFrameClass`: if tuples in general position have common extensions, the
  classes `⟨a⟩` generate the coinvariants, so that linear maps
  (`TauCeti.topFrameCoinvariants_hom_ext`) and, for `k = ℤ`, additive maps
  (`TauCeti.topFrameCoinvariants_addHom_ext`) are determined by their values on them.
* `TauCeti.topFrameClass_ne_zero`: the classes `⟨a₁, …, aₙ⟩` are nonzero for even `n` and
  nontrivial `k` and `R`.

## References

* A. A. Suslin, *Homology of `GL_n`, characteristic classes and Milnor K-theory*, in Algebraic
  K-theory, number theory, geometry and analysis, Lecture Notes in Math. 1046, Springer, 1984,
  357–375, §2.
-/

public section

noncomputable section

open CategoryTheory Limits Matrix

namespace TauCeti

universe u w

section Homology

variable (k : Type w) [Ring k] (R : Type u) [Ring R] (n : ℕ)

/-- The **top homology of the complex of frames** of `Rⁿ`, in degree `n`, as a representation of
`GL_n(R)`. -/
abbrev topFrameHomology : Rep.{max w u} k (GL (Fin n) R) :=
  ((frameSystem R (Fin n)).chainComplex k).homology n

/-- The frame complex and the complex of tuples in general position have the same cycles in degree
`n`, since they agree in degrees `≤ n`. -/
private instance isIso_cyclesMap :
    IsIso (HomologicalComplex.cyclesMap (ColumnSystem.chainComplexInclusion k
      (frameSystem_carrier_subset_generalPositionSystem_carrier (R := R) (m := Fin n))) n) :=
  ShortComplex.isIso_cyclesMap_of_isIso_of_mono' _
    (ColumnSystem.isIso_chainComplexInclusion_f k _
      (generalPositionSystem_carrier_eq_frameSystem_carrier_of_le (by simp)).symm)
    (ColumnSystem.mono_chainComplexInclusion_f k _ _)

/-- The map sending an `(n + 1)`-tuple of vectors of `Rⁿ` in general position to the class of the
alternating sum of its faces, a cycle of the complex of frames; see
`TauCeti.topFrameHomologyι_topFrameBoundary_single`. -/
def topFrameBoundary :
    Rep.ofMulAction k (GL (Fin n) R) ((generalPositionSystem R (Fin n)).carrier (n + 1)) ⟶
      topFrameHomology k R n :=
  ((generalPositionSystem R (Fin n)).chainComplexXIso k (n + 1)).inv ≫
    ((generalPositionSystem R (Fin n)).chainComplex k).toCycles (n + 1) n ≫
      inv (HomologicalComplex.cyclesMap (ColumnSystem.chainComplexInclusion k
        (frameSystem_carrier_subset_generalPositionSystem_carrier (R := R) (m := Fin n))) n) ≫
        ((frameSystem R (Fin n)).chainComplex k).homologyπ n

/-- The boundary of an `(n + 2)`-tuple in general position has trivial class. -/
@[reassoc (attr := simp)]
theorem d_comp_topFrameBoundary :
    (generalPositionSystem R (Fin n)).d k (n + 1) ≫ topFrameBoundary k R n = 0 := by
  have h := ((generalPositionSystem R (Fin n)).chainComplex k).d_toCycles (n + 2) (n + 1) n
  rw [ColumnSystem.chainComplex_d, Category.assoc, Category.assoc] at h
  rw [topFrameBoundary, ← cancel_epi ((generalPositionSystem R (Fin n)).chainComplexXIso k _).hom,
    reassoc_of% h, zero_comp, comp_zero]

/-- If tuples in general position have common extensions
(`TauCeti.HasGeneralPositionVector`), the top homology of the complex of frames is generated by
the classes of the tuples in general position. -/
theorem topFrameBoundary_surjective [HasGeneralPositionVector R (Fin n)] :
    Function.Surjective (topFrameBoundary k R n).hom := by
  have := HomologicalComplex.epi_toCycles_of_exactAt (i := n + 1)
    (generalPositionSystem_chainComplex_exactAt (R := R) (m := Fin n) k n) (by simp)
  rw [← Rep.epi_iff_surjective, topFrameBoundary]
  infer_instance

/-- The **coinvariants of the top homology of the complex of frames** of `Rⁿ`. For `k = ℤ` this is
Suslin's group `Sₙ(R)`. -/
abbrev topFrameCoinvariants (k : Type w) [CommRing k] (R : Type u) [Ring R] (n : ℕ) : Type _ :=
  (topFrameHomology k R n).ρ.Coinvariants

end Homology

section Cycles

variable (k : Type w) [Ring k] (R : Type u) [Ring R] [RankCondition R] (n : ℕ)

/-- Over a ring satisfying the rank condition there are no frames of `Rⁿ` with `n + 1` columns, so
the top homology of the complex of frames consists of cycles. -/
private instance isIso_homologyπ :
    IsIso (((frameSystem R (Fin n)).chainComplex k).homologyπ n) :=
  HomologicalComplex.isIso_homologyπ _ (n + 1) n (by simp)
    ((isZero_frameSystem_chainComplex_X_of_card_lt k (by simp)).eq_of_src _ _)

/-- For a ring `R` satisfying the rank condition, for instance a nontrivial commutative ring, the
inclusion of the top homology, a group of cycles, in the chains on the `n`-tuples of vectors of `Rⁿ`
in general position, which are the frames with `n` columns
(`TauCeti.generalPositionSystem_carrier_eq_frameSystem_carrier_of_le`). -/
def topFrameHomologyι : topFrameHomology k R n ⟶
    Rep.ofMulAction k (GL (Fin n) R) ((generalPositionSystem R (Fin n)).carrier n) :=
  inv (((frameSystem R (Fin n)).chainComplex k).homologyπ n) ≫
    HomologicalComplex.cyclesMap (ColumnSystem.chainComplexInclusion k
      (frameSystem_carrier_subset_generalPositionSystem_carrier (R := R) (m := Fin n))) n ≫
      ((generalPositionSystem R (Fin n)).chainComplex k).iCycles n ≫
        ((generalPositionSystem R (Fin n)).chainComplexXIso k n).hom

/-- The map `TauCeti.topFrameHomologyι` sends the class of a cycle of the complex of frames to this
cycle, its frames regarded as tuples in general position. -/
@[reassoc (attr := simp)]
theorem homologyπ_comp_topFrameHomologyι :
    ((frameSystem R (Fin n)).chainComplex k).homologyπ n ≫ topFrameHomologyι k R n =
      ((frameSystem R (Fin n)).chainComplex k).iCycles n ≫
        ((frameSystem R (Fin n)).chainComplexXIso k n).hom ≫
          ColumnSystem.inclusionHom k
            (frameSystem_carrier_subset_generalPositionSystem_carrier (R := R) (m := Fin n)) n := by
  simp [topFrameHomologyι]

instance mono_topFrameHomologyι : Mono (topFrameHomologyι k R n) := by
  rw [topFrameHomologyι]
  infer_instance

/-- For `n = 0` every chain is a cycle, so the top homology consists of all chains. -/
instance isIso_topFrameHomologyι_zero : IsIso (topFrameHomologyι k R 0) := by
  rw [topFrameHomologyι]
  infer_instance

/-- The top homology consists of cycles; see `TauCeti.exact_topFrameHomologyι_d` for the
converse. -/
@[reassoc (attr := simp)]
theorem topFrameHomologyι_comp_d :
    topFrameHomologyι k R (n + 1) ≫ (generalPositionSystem R (Fin (n + 1))).d k n = 0 := by
  have h := ((generalPositionSystem R (Fin (n + 1))).chainComplex k).iCycles_d (n + 1) n
  rw [ColumnSystem.chainComplex_d, ← Category.assoc, ← Category.assoc,
    ← cancel_mono ((generalPositionSystem R (Fin (n + 1))).chainComplexXIso k n).hom] at h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_comp] at h
  simp only [topFrameHomologyι, Category.assoc, h, comp_zero]

/-- The image of the top homology of the complex of frames of `Rⁿ⁺¹` in the chains is the group of
all cycles. -/
theorem exact_topFrameHomologyι_d : Function.Exact
    (topFrameHomologyι k R (n + 1)).hom ((generalPositionSystem R (Fin (n + 1))).d k n).hom := by
  let D := generalPositionSystem R (Fin (n + 1))
  let K := D.chainComplex k
  let S := ShortComplex.mk (topFrameHomologyι k R (n + 1)) (D.d k n)
    (topFrameHomologyι_comp_d k R n)
  let S' := ShortComplex.mk (K.iCycles (n + 1)) (K.d (n + 1) n) (K.iCycles_d ..)
  let φ : S ⟶ S' :=
    { τ₁ := inv (((frameSystem R (Fin (n + 1))).chainComplex k).homologyπ (n + 1)) ≫
        HomologicalComplex.cyclesMap (ColumnSystem.chainComplexInclusion k
          (frameSystem_carrier_subset_generalPositionSystem_carrier (R := R) (m := Fin (n + 1)))) _
      τ₂ := (D.chainComplexXIso k _).inv
      τ₃ := (D.chainComplexXIso k _).inv
      comm₁₂ := by simp [S, S', K, D, topFrameHomologyι]
      comm₂₃ := by simp [S, S', K] }
  have : IsIso φ.τ₁ := inferInstanceAs (IsIso (inv _ ≫ _))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (D.chainComplexXIso k _).inv)
  have : Mono φ.τ₃ := inferInstanceAs (Mono (D.chainComplexXIso k _).inv)
  exact (Rep.exact_iff_function_exact S).1 ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
    (S'.exact_of_f_is_kernel (K.cyclesIsKernel _ _ (by simp))))

/-- A chain on the `n`-tuples of vectors of `Rⁿ` in general position comes from the top homology
exactly when the corresponding chain on words of columns has no boundary. Unlike
`TauCeti.exact_topFrameHomologyι_d`, this covers all `n` at once. -/
theorem mem_range_topFrameHomologyι_iff
    {z : MonoidAlgebra k ((generalPositionSystem R (Fin n)).carrier n)} :
    z ∈ LinearMap.range (topFrameHomologyι k R n).hom.toLinearMap ↔
      wordBoundary k (Fin n → R) (ColumnSystem.wordChain _ k n z) = 0 := by
  cases n with
  | zero =>
    have hsurj := (Rep.epi_iff_surjective (topFrameHomologyι k R 0)).1 inferInstance
    exact iff_of_true (hsurj z) (ColumnSystem.wordBoundary_wordChain_zero _ k z)
  | succ n =>
    rw [← ColumnSystem.wordChain_d, map_eq_zero_iff _ (ColumnSystem.wordChain_injective _ k n)]
    exact (exact_topFrameHomologyι_d k R n z).symm

/-- The top homology embeds in the chains. -/
theorem topFrameHomologyι_injective : Function.Injective (topFrameHomologyι k R n).hom :=
  (Rep.mono_iff_injective _).1 inferInstance

/-- The cycle attached to an `(n + 1)`-tuple in general position is its boundary. -/
@[reassoc (attr := simp)]
theorem topFrameBoundary_comp_topFrameHomologyι :
    topFrameBoundary k R n ≫ topFrameHomologyι k R n =
      (generalPositionSystem R (Fin n)).d k n := by
  simp only [topFrameBoundary, topFrameHomologyι, Category.assoc, IsIso.hom_inv_id_assoc,
    IsIso.inv_hom_id_assoc]
  simp

variable {R n} in
/-- The class attached to an `(n + 1)`-tuple `A` in general position is that of the alternating sum
of its faces. -/
@[simp]
theorem topFrameHomologyι_topFrameBoundary_single
    (A : (generalPositionSystem R (Fin n)).carrier (n + 1)) (r : k) :
    (dsimp% only ((topFrameHomologyι k R n).hom
      ((topFrameBoundary k R n).hom (MonoidAlgebra.single A r)))) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
        MonoidAlgebra.single (ColumnSystem.face _ i A) r := by
  rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp,
    topFrameBoundary_comp_topFrameHomologyι, ColumnSystem.d_hom_single]

/-- If `R` satisfies the rank condition and tuples in general position have common extensions
(`TauCeti.HasGeneralPositionVector`), the relations between the classes of the
`(n + 1)`-tuples in general position in the top homology of the complex of frames are generated by
the boundaries of the `(n + 2)`-tuples. -/
theorem exact_d_topFrameBoundary [HasGeneralPositionVector R (Fin n)] :
    Function.Exact ((generalPositionSystem R (Fin n)).d k (n + 1)).hom
      (topFrameBoundary k R n).hom := by
  let D := generalPositionSystem R (Fin n)
  have hD := (HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)).1
    (generalPositionSystem_chainComplex_exactAt (R := R) (m := Fin n) k (n + 1))
  let S := ShortComplex.mk (D.d k (n + 1)) (topFrameBoundary k R n)
    (d_comp_topFrameBoundary k R n)
  let φ : S ⟶ (D.chainComplex k).sc' (n + 2) (n + 1) n :=
    { τ₁ := (D.chainComplexXIso k _).inv
      τ₂ := (D.chainComplexXIso k _).inv
      τ₃ := topFrameHomologyι k R n ≫ (D.chainComplexXIso k n).inv
      comm₁₂ := by simp [S]
      comm₂₃ := by simp [S, D, topFrameBoundary_comp_topFrameHomologyι_assoc] }
  have : IsIso φ.τ₁ := inferInstanceAs (IsIso (D.chainComplexXIso k _).inv)
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (D.chainComplexXIso k _).inv)
  have : Mono φ.τ₃ := inferInstanceAs (Mono (topFrameHomologyι k R n ≫ _))
  exact (Rep.exact_iff_function_exact S).1
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hD)

end Cycles

section Class

variable (k : Type w) [CommRing k] {R : Type u} [CommRing R] {n : ℕ}

/-- For an `(n + 2)`-tuple `B` whose faces have the coordinates described in
`TauCeti.exists_mem_generalPositionSystem_generalPositionCoord_face_eq`, the alternating sum of the
values of `f` at the coordinates of the faces vanishes exactly when `f` satisfies the exchange
relation for `a`, `l` and `u`. -/
private theorem sum_smul_generalPositionCoord_face_eq_zero_iff {M : Type*} [AddCommGroup M]
    (f : (Fin n → Rˣ) → M) {B : (generalPositionSystem R (Fin n)).carrier (n + 2)}
    {a l : Fin n → Rˣ} {u : Fin n → Fin n → Rˣ}
    (h1 : generalPositionCoord (ColumnSystem.face _ (Fin.last (n + 1)) B) = a)
    (h2 : generalPositionCoord (ColumnSystem.face _ (Fin.last n).castSucc B) = l * a)
    (h3 : ∀ i : Fin n, generalPositionCoord (ColumnSystem.face _ i.castSucc.castSucc B) =
      i.castSucc.removeNth (Fin.snoc (a * u i) (l i) : Fin (n + 1) → Rˣ)) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f (generalPositionCoord (ColumnSystem.face _ i B)) =
        0 ↔
      f (l * a) - f a = ∑ i : Fin n, (-1 : ℤ) ^ (n + 1 + i : ℕ) •
        f (i.castSucc.removeNth (Fin.snoc (a * u i) (l i) : Fin (n + 1) → Rˣ)) := by
  simp only [Fin.sum_univ_castSucc, h1, h2, h3, Fin.val_castSucc, Fin.val_last, pow_add _ (n + 1),
    mul_smul, ← Finset.smul_sum]
  generalize ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • f _ = s
  obtain hn | hn := neg_one_pow_eq_or ℤ n <;> simp only [pow_succ, hn] <;> grind

/-- The class `⟨a₁, …, aₙ⟩` in the coinvariants of the top homology of the complex of frames of
`Rⁿ`: that of the alternating sum of the faces of `(e₁, …, eₙ, ∑ aᵢ eᵢ)`. -/
def topFrameClass (a : Fin n → Rˣ) : topFrameCoinvariants k R n :=
  Representation.Coinvariants.mk _
    ((topFrameBoundary k R n).hom (MonoidAlgebra.single (standardGeneralPosition a) 1))

/-- Unfolding `TauCeti.topFrameClass` as the class of the boundary of `(e₁, …, eₙ, ∑ aᵢ eᵢ)`. -/
theorem topFrameClass_def (a : Fin n → Rˣ) :
    topFrameClass k a = Representation.Coinvariants.mk (topFrameHomology k R n).ρ
      ((topFrameBoundary k R n).hom (MonoidAlgebra.single (standardGeneralPosition a) 1)) :=
  (rfl)

/-- The class of the alternating sum of the faces of an `(n + 1)`-tuple in general position is
`⟨a₁, …, aₙ⟩`, for `aᵢ` the coordinates of its last vector in the basis formed by the others. -/
@[simp]
theorem mk_topFrameBoundary_hom_single
    (A : (generalPositionSystem R (Fin n)).carrier (n + 1)) (r : k) :
    (dsimp% only (Representation.Coinvariants.mk (topFrameHomology k R n).ρ
      ((topFrameBoundary k R n).hom (MonoidAlgebra.single A r)))) =
      r • topFrameClass k (generalPositionCoord A) := by
  obtain ⟨g, hg⟩ := exists_smul_standardGeneralPosition_generalPositionCoord_eq A
  have hr : (MonoidAlgebra.single A r : MonoidAlgebra k _) = r • MonoidAlgebra.single A 1 := by
    simp
  rw [hr, map_smul, map_smul]
  conv_lhs => rw [← hg, Rep.ofMulAction_hom_single_smul, Representation.Coinvariants.mk_self_apply]
  rw [topFrameClass]

/-- **The exchange relation** (Suslin). Let `a` and `l` be `n`-tuples of units of a commutative ring
such that `lₖ - lᵢ` is a unit for `k ≠ i`. Then
`⟨l₁ a₁, …, lₙ aₙ⟩ - ⟨a₁, …, aₙ⟩ = ∑ᵢ (-1) ^ (n + i) ⟨a₁ (l₁ - lᵢ), …, aₙ (lₙ - lᵢ), lᵢ⟩`,
where the `i`-th entry `aᵢ (lᵢ - lᵢ)` is omitted from the `i`-th term and `i` runs from `1` to `n`.
Here the index `i : Fin n` starts at `0`, which changes the sign to `(-1) ^ (n + 1 + i)`, and
`u i k` is the unit `lₖ - lᵢ`; the values `u i i` do not matter. -/
theorem topFrameClass_mul_sub_topFrameClass (a l : Fin n → Rˣ) (u : Fin n → Fin n → Rˣ)
    (hu : ∀ i k, k ≠ i → (u i k : R) = l k - l i) :
    topFrameClass k (l * a) - topFrameClass k a = ∑ i : Fin n, (-1 : ℤ) ^ (n + 1 + i) •
      topFrameClass k (i.castSucc.removeNth (Fin.snoc (a * u i) (l i) : Fin (n + 1) → Rˣ)) := by
  obtain ⟨B, h1, h2, h3⟩ := exists_mem_generalPositionSystem_generalPositionCoord_face_eq a l u hu
  refine (sum_smul_generalPositionCoord_face_eq_zero_iff _ h1 h2 h3).1 ?_
  have h : (topFrameBoundary k R n).hom
      (((generalPositionSystem R (Fin n)).d k (n + 1)).hom (MonoidAlgebra.single B 1)) = 0 := by
    rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp, d_comp_topFrameBoundary]
    simp
  rw [ColumnSystem.d_hom_single] at h
  have h' := congrArg (Representation.Coinvariants.mk (topFrameHomology k R n).ρ) h
  simpa only [map_sum, map_zsmul, mk_topFrameBoundary_hom_single, one_smul, map_zero] using h'

/-- **Coning off a cycle.** Write a class `x` in the top homology as a combination `∑ cᵢ Aᵢ` of
frames with `n` columns, and let `v` be a vector whose coordinates in the basis of the columns of
each `Aᵢ` are units `aᵢ`. Then the class of `x` in the coinvariants is `(-1)ⁿ ∑ cᵢ ⟨aᵢ⟩`. -/
theorem mk_eq_sum_smul_topFrameClass [Nontrivial R] {κ : Type*} {s : Finset κ} {c : κ → k}
    {A : κ → (generalPositionSystem R (Fin n)).carrier n} {a : κ → Fin n → Rˣ} {v : Fin n → R}
    {x : topFrameHomology k R n}
    (hx : (topFrameHomologyι k R n).hom x = ∑ i ∈ s, MonoidAlgebra.single (A i) (c i))
    (ha : ∀ i ∈ s, (A i : Matrix (Fin n) (Fin n) R) *ᵥ (fun r ↦ (a i r : R)) = v) :
    Representation.Coinvariants.mk (topFrameHomology k R n).ρ x =
      (-1 : ℤ) ^ n • ∑ i ∈ s, c i • topFrameClass k (a i) := by
  have hunit (i : κ) : ∃ g : GL (Fin n) R, (g : Matrix (Fin n) (Fin n) R) = A i :=
    mem_unimodularFrames_iff_isUnit.1
      ((mem_generalPositionSystem_carrier_iff_of_le (by simp)).1 (A i).property)
  choose g hg using hunit
  -- the cone `∑ cᵢ (Aᵢ, v)`, whose boundary is `(-1)ⁿ x`
  let y : MonoidAlgebra k ((generalPositionSystem R (Fin n)).carrier (n + 1)) :=
    ∑ i ∈ s, MonoidAlgebra.single (g i • standardGeneralPosition (a i)) (c i)
  have hword : ColumnSystem.wordChain _ k (n + 1) y =
      (ColumnSystem.wordChain _ k n ((topFrameHomologyι k R n).hom x)).mapDomain (· ++ [v]) := by
    rw [hx, map_sum, map_sum, Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ColumnSystem.wordChain_single, ColumnSystem.wordChain_single, Finsupp.mapDomain_single,
      List.ofFn_succ', List.concat_eq_append]
    congr
    · ext j r
      simp [mul_snocCol, hg]
    · ext r
      simp [mul_snocCol, hg, ha i hi]
  have hy : (topFrameBoundary k R n).hom y = (-1 : ℤ) ^ n • x := by
    refine topFrameHomologyι_injective k R n (ColumnSystem.wordChain_injective _ k n ?_)
    have hcycle : wordBoundary k (Fin n → R)
        (ColumnSystem.wordChain _ k n ((topFrameHomologyι k R n).hom x)) = 0 :=
      (mem_range_topFrameHomologyι_iff k R n).1 ⟨x, rfl⟩
    rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp,
      topFrameBoundary_comp_topFrameHomologyι, ColumnSystem.wordChain_d, hword,
      wordBoundary_mapDomain_append k (ColumnSystem.wordChain_mem_supported _ k _), map_zsmul,
      map_zsmul, hcycle]
    simp
  have h := congrArg (Representation.Coinvariants.mk (topFrameHomology k R n).ρ) hy
  simp only [y, map_sum, map_zsmul, mk_topFrameBoundary_hom_single,
    generalPositionCoord_smul_standardGeneralPosition] at h
  rw [h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

variable {k} in
/-- Every class in the coinvariants comes from a cycle `∑ cᵢ Aᵢ` to which
`TauCeti.mk_eq_sum_smul_topFrameClass` applies, if tuples in general position have common
extensions: some vector `v` has units `aᵢ` as coordinates in the basis of the columns of each
`Aᵢ`. -/
theorem exists_mk_eq_and_forall_mulVec_eq [Nontrivial R] [HasGeneralPositionVector R (Fin n)]
    (x : topFrameCoinvariants k R n) :
    ∃ (y : topFrameHomology k R n) (s : Finset ((generalPositionSystem R (Fin n)).carrier n))
      (c : (generalPositionSystem R (Fin n)).carrier n → k)
      (a : (generalPositionSystem R (Fin n)).carrier n → Fin n → Rˣ) (v : Fin n → R),
      Representation.Coinvariants.mk _ y = x ∧
      (topFrameHomologyι k R n).hom y = ∑ A ∈ s, MonoidAlgebra.single A (c A) ∧
      ∀ A ∈ s, (A : Matrix (Fin n) (Fin n) R) *ᵥ (fun i ↦ (a A i : R)) = v := by
  obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  let z : MonoidAlgebra k ((generalPositionSystem R (Fin n)).carrier n) :=
    (topFrameHomologyι k R n).hom y
  obtain ⟨v, a, ha⟩ := exists_forall_mulVec_eq z.coeff.support
  exact ⟨y, z.coeff.support, z.coeff, a, v, rfl, (MonoidAlgebra.sum_coeff_single z).symm, ha⟩

/-- For `n = 1` the classes are additive: `⟨a b⟩ = ⟨a⟩ + ⟨b⟩`. -/
theorem topFrameClass_singleton_mul (a b : Rˣ) :
    topFrameClass k ![a * b] = topFrameClass k ![a] + topFrameClass k ![b] := by
  have h := topFrameClass_mul_sub_topFrameClass k ![b] ![a] 1
    fun i j h ↦ (h (Subsingleton.elim _ _)).elim
  rw [← sub_eq_iff_eq_add]
  convert h using 1
  · congr 2
    ext i; fin_cases i; simp
  · simp

/-- For even `n` and nontrivial commutative rings `k` and `R`, the classes `⟨a₁, …, aₙ⟩` are
nonzero. -/
theorem topFrameClass_ne_zero [Nontrivial k] [Nontrivial R] (hn : Even n) (a : Fin n → Rˣ) :
    topFrameClass k a ≠ 0 := by
  -- the sum of the coefficients of a chain defines a linear form with the value `1` on `⟨a⟩`
  let ε : (Representation.ofMulAction k (GL (Fin n) R)
      ((generalPositionSystem R (Fin n)).carrier n)).Coinvariants →ₗ[k] k :=
    Representation.ofMulActionCoinvariantsLift (fun _ ↦ 1) fun _ _ ↦ rfl
  have h1 : ε (Representation.Coinvariants.map _ _ (topFrameHomologyι k R n).hom
      (topFrameClass k a)) = 1 := by
    rw [topFrameClass, Representation.Coinvariants.map_mk,
      topFrameHomologyι_topFrameBoundary_single]
    simp only [map_sum, map_zsmul, ε, Representation.ofMulActionCoinvariantsLift_mk_single,
      one_smul, ← Finset.sum_smul]
    rw [Fin.sum_neg_one_pow, ite_eq_right (by simpa [Nat.even_add_one] using hn), one_smul]
  intro h0
  rw [h0, map_zero, map_zero] at h1
  exact zero_ne_one h1

end Class

section Presentation

variable (k : Type w) [CommRing k] {R : Type u} [CommRing R] {n : ℕ}

section Lift

variable {k} {M : Type*} [AddCommGroup M] [Module k M]

/-- The linear map out of the coinvariants of the chains on `(n + 1)`-tuples in general position
which sends a tuple with coordinates `a` to `f a`. -/
private def generalPositionLift (f : (Fin n → Rˣ) → M) :
    Representation.Coinvariants (Representation.ofMulAction k (GL (Fin n) R)
      ((generalPositionSystem R (Fin n)).carrier (n + 1))) →ₗ[k] M :=
  Representation.ofMulActionCoinvariantsLift (f ∘ generalPositionCoord) fun g A ↦ by
    rw [Function.comp_apply, Function.comp_apply, generalPositionCoord_smul]

private theorem generalPositionLift_mk_single (f : (Fin n → Rˣ) → M)
    (A : (generalPositionSystem R (Fin n)).carrier (n + 1)) :
    generalPositionLift (k := k) f (Representation.Coinvariants.mk _ (MonoidAlgebra.single A 1)) =
      f (generalPositionCoord A) := by
  rw [generalPositionLift, Representation.ofMulActionCoinvariantsLift_mk_single, one_smul,
    Function.comp_apply]

private theorem generalPositionLift_comp_d {f : (Fin n → Rˣ) → M}
    (hf : ∀ (a l : Fin n → Rˣ) (u : Fin n → Fin n → Rˣ),
      (∀ i k, k ≠ i → (u i k : R) = l k - l i) →
        f (l * a) - f a = ∑ i : Fin n, (-1 : ℤ) ^ (n + 1 + i : ℕ) •
          f (i.castSucc.removeNth (Fin.snoc (a * u i) (l i) : Fin (n + 1) → Rˣ))) :
    generalPositionLift (k := k) f ∘ₗ Representation.Coinvariants.map _ _
      ((generalPositionSystem R (Fin n)).d k (n + 1)).hom = 0 := by
  refine Representation.Coinvariants.hom_ext ((MonoidAlgebra.basis _ k).ext fun B ↦ ?_)
  obtain ⟨a, l, u, hu, h1, h2, h3⟩ := exists_units_generalPositionCoord_face_eq B
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.Coinvariants.map_mk,
    MonoidAlgebra.basis_apply, ColumnSystem.d_hom_single]
  simp only [map_sum, map_zsmul, generalPositionLift_mk_single]
  exact (sum_smul_generalPositionCoord_face_eq_zero_iff f h1 h2 h3).2 (hf a l u hu)

end Lift

variable [HasGeneralPositionVector R (Fin n)]

variable (R n) in
/-- If tuples in general position have common extensions
(`TauCeti.HasGeneralPositionVector`), the coinvariants of the top homology of the complex of
frames are generated by the classes `⟨a₁, …, aₙ⟩`. -/
theorem span_range_topFrameClass :
    Submodule.span k (Set.range (topFrameClass k : (Fin n → Rˣ) → topFrameCoinvariants k R n)) =
      ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  obtain ⟨z, rfl⟩ := topFrameBoundary_surjective k R n y
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, Submodule.zero_mem]
  | add z w hz hw =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hz trivial) (hw trivial)
  | single A r =>
    rw [mk_topFrameBoundary_hom_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

variable {k} {M : Type*} [AddCommGroup M] [Module k M]

/-- If tuples in general position have common extensions
(`TauCeti.HasGeneralPositionVector`), linear maps out of the coinvariants of the top homology
agreeing on every `⟨a₁, …, aₙ⟩` are equal. -/
@[ext (high + 1)]
theorem topFrameCoinvariants_hom_ext {f g : topFrameCoinvariants k R n →ₗ[k] M}
    (h : ∀ a, f (topFrameClass k a) = g (topFrameClass k a)) : f = g :=
  LinearMap.ext_on_range (span_range_topFrameClass k R n) h

/-- If tuples in general position have common extensions
(`TauCeti.HasGeneralPositionVector`), additive maps out of the coinvariants of the top integral
homology agreeing on every `⟨a₁, …, aₙ⟩` are equal. -/
@[ext (high + 1)]
theorem topFrameCoinvariants_addHom_ext {f g : topFrameCoinvariants ℤ R n →+ M}
    (h : ∀ a, f (topFrameClass ℤ a) = g (topFrameClass ℤ a)) : f = g := by
  -- the `ℤ`-module structure of the coinvariants is that of the underlying additive group
  let inst : Module ℤ (topFrameCoinvariants ℤ R n) := Representation.Coinvariants.instModule _
  let L (f : topFrameCoinvariants ℤ R n →+ M) : topFrameCoinvariants ℤ R n →ₗ[ℤ] M :=
    { f with
      map_smul' := fun r x ↦ (congrArg f (int_smul_eq_zsmul inst r x)).trans (map_zsmul f r x) }
  have hL : L f = L g := topFrameCoinvariants_hom_ext h
  exact AddMonoidHom.ext fun x ↦ DFunLike.congr_fun hL x

/-- **The presentation of the coinvariants of the top homology**, for a nontrivial
commutative ring `R` for which tuples in general position have common extensions
(`TauCeti.HasGeneralPositionVector`): a function `f` of `n` units which satisfies the exchange
relation `TauCeti.topFrameClass_mul_sub_topFrameClass` extends to a linear map sending
`⟨a₁, …, aₙ⟩` to `f a`. -/
def topFrameCoinvariantsLift [Nontrivial R] (f : (Fin n → Rˣ) → M)
    (hf : ∀ (a l : Fin n → Rˣ) (u : Fin n → Fin n → Rˣ),
      (∀ i k, k ≠ i → (u i k : R) = l k - l i) →
        f (l * a) - f a = ∑ i : Fin n, (-1 : ℤ) ^ (n + 1 + i : ℕ) •
          f (i.castSucc.removeNth (Fin.snoc (a * u i) (l i) : Fin (n + 1) → Rˣ))) :
    topFrameCoinvariants k R n →ₗ[k] M :=
  LinearMap.liftOfSurjective
    (Representation.IntertwiningMap.coinvariantsMap_surjective (topFrameBoundary_surjective k R n))
    ⟨generalPositionLift f, (LinearMap.exact_iff.1
      (Representation.IntertwiningMap.exact_coinvariantsMap (exact_d_topFrameBoundary k R n)
        (topFrameBoundary_surjective k R n))).trans_le
      (LinearMap.range_le_ker_iff.2 (generalPositionLift_comp_d hf))⟩

/-- `TauCeti.topFrameCoinvariantsLift f hf` sends `⟨a₁, …, aₙ⟩` to `f a`. -/
@[simp]
theorem topFrameCoinvariantsLift_topFrameClass [Nontrivial R] (f : (Fin n → Rˣ) → M)
    (hf) (a : Fin n → Rˣ) : topFrameCoinvariantsLift (k := k) f hf (topFrameClass k a) = f a := by
  have h : topFrameClass k a = Representation.Coinvariants.map _ _ (topFrameBoundary k R n).hom
    (Representation.Coinvariants.mk _ (MonoidAlgebra.single (standardGeneralPosition a) 1)) := by
    rw [topFrameClass, Representation.Coinvariants.map_mk]
  rw [topFrameCoinvariantsLift, h, LinearMap.equivOfSurjective_apply,
    generalPositionLift_mk_single, generalPositionCoord_standardGeneralPosition]

end Presentation

section LowDegrees

variable (k : Type w) [CommRing k] (R : Type u) [CommRing R]

/-- For `n = 0` and a nontrivial commutative ring the coinvariants are the coefficient ring, with
basis the class `⟨⟩` of the empty frame. -/
def topFrameCoinvariantsZeroEquiv [Nontrivial R] : topFrameCoinvariants k R 0 ≃ₗ[k] k :=
  .ofLinearMap (topFrameCoinvariantsLift (fun _ ↦ 1) fun _ _ _ _ ↦ by simp)
    (LinearMap.toSpanSingleton k _ (topFrameClass k ![]))
    (by ext; simp) (by ext a; simp [Subsingleton.elim a ![]])

@[simp]
theorem topFrameCoinvariantsZeroEquiv_topFrameClass [Nontrivial R] (a : Fin 0 → Rˣ) :
    topFrameCoinvariantsZeroEquiv k R (topFrameClass k a) = 1 := by
  simp [topFrameCoinvariantsZeroEquiv]

@[simp]
theorem topFrameCoinvariantsZeroEquiv_symm_apply [Nontrivial R] (r : k) :
    (topFrameCoinvariantsZeroEquiv k R).symm r = r • topFrameClass k ![] := by
  simp [topFrameCoinvariantsZeroEquiv]

/-- The homomorphism `a ↦ ⟨a⟩` from the units of `R` to the integral coinvariants for `n = 1`. -/
private def topFrameClassOneHom : Additive Rˣ →+ topFrameCoinvariants ℤ R 1 :=
  AddMonoidHom.mk' (fun a ↦ topFrameClass ℤ ![a.toMul]) fun a b ↦
    topFrameClass_singleton_mul ℤ a.toMul b.toMul

private theorem topFrameClassOneHom_ofMul (a : Fin 1 → Rˣ) :
    topFrameClassOneHom R (Additive.ofMul (a 0)) = topFrameClass ℤ a := by
  have ha : ![a 0] = a := funext fun i ↦ by simp [Subsingleton.elim i 0]
  rw [topFrameClassOneHom, AddMonoidHom.mk'_apply, toMul_ofMul, ha]

private theorem topFrameClassOneHom_bijective : Function.Bijective (topFrameClassOneHom R) := by
  refine ⟨?_, AddMonoidHom.range_eq_top.1 ?_⟩
  · -- over the zero ring there is only one unit, and otherwise `⟨a⟩ ↦ a` is defined
    obtain _ | _ := subsingleton_or_nontrivial R
    · exact Function.injective_of_subsingleton _
    have h0 : ∀ i : Fin 1, i.castSucc.succAbove 0 = Fin.last 1 := by decide
    let f := topFrameCoinvariantsLift (k := ℤ) (R := R) (n := 1)
      (fun a ↦ Additive.ofMul (a 0)) fun a l u _ ↦ by
        -- `Fin.last 1` is not to be evaluated, so that `Fin.snoc_last` applies
        simp [Fin.removeNth_apply, h0, Fin.snoc_last, -Fin.reduceLast]
    refine Function.LeftInverse.injective (g := f) fun a ↦ ?_
    simp [f, topFrameClassOneHom]
  · -- the quotient map by the range vanishes on every class `⟨a⟩`
    refine (QuotientAddGroup.ker_mk' _).symm.trans (AddMonoidHom.ker_eq_top_iff.2 ?_)
    refine topFrameCoinvariants_addHom_ext fun a ↦ ?_
    rw [QuotientAddGroup.mk'_apply, zero_apply, QuotientAddGroup.eq_zero_iff]
    exact ⟨_, topFrameClassOneHom_ofMul R a⟩

/-- For `n = 1` and integral coefficients the coinvariants are the units of `R`, written additively,
the class `⟨a⟩` corresponding to `a`. -/
def topFrameCoinvariantsOneEquiv : topFrameCoinvariants ℤ R 1 ≃+ Additive Rˣ :=
  (AddEquiv.ofBijective _ (topFrameClassOneHom_bijective R)).symm

@[simp]
theorem topFrameCoinvariantsOneEquiv_symm_apply (a : Additive Rˣ) :
    (topFrameCoinvariantsOneEquiv R).symm a = topFrameClass ℤ ![a.toMul] := by
  simp [topFrameCoinvariantsOneEquiv, topFrameClassOneHom]

@[simp]
theorem topFrameCoinvariantsOneEquiv_topFrameClass (a : Fin 1 → Rˣ) :
    topFrameCoinvariantsOneEquiv R (topFrameClass ℤ a) = Additive.ofMul (a 0) := by
  rw [topFrameCoinvariantsOneEquiv, AddEquiv.symm_apply_eq, AddEquiv.ofBijective_apply,
    topFrameClassOneHom_ofMul]

end LowDegrees

end TauCeti
