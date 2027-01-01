/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Sign
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Parabolic.Projection
import TauCeti.Algebra.Lie.OfAssociative

/-!
# The Harish-Chandra homomorphism of a graded Lie algebra

Let `𝔤` be a Lie algebra graded by `ℤ`. Its piece `𝔪` of degree zero, the sum `𝔫` of the pieces of
positive degree and the sum `𝔫⁻` of the pieces of negative degree are subalgebras, and
`𝔤 = 𝔫 ⊕ (𝔪 ⊕ 𝔫⁻)`. Every parabolic subalgebra of a reductive Lie algebra, with a choice of Levi
factor, arises in this way as `𝔪 ⊕ 𝔫`: the grading is given by the eigenvalues of `ad h` for a
suitable element `h` of the centre of `𝔪`. This file specializes the relative Harish-Chandra
homomorphism `TauCeti.UniversalEnvelopingAlgebra.parabolicCenterHom` to this situation, as
`TauCeti.gradedCenterHom : Z(U(𝔤)) → Z(U(𝔪))`.

Suppose that there is a grading element `h`, with `⁅h, x⁆ = n x` for `x` of degree `n`. A central
element `z` commutes with `h`, so it has no component of negative degree, and `z` is congruent to
its image in `U(𝔪)` modulo `𝔫 U(𝔤)`. Hence a linear map from a `𝔤`-module to an `𝔪`-module which
intertwines the actions of `𝔪` and factors through the coinvariants of `𝔫` intertwines the action
of `z` with that of its image. An example is the restriction to the Levi subgroup of functions
invariant under the unipotent radical, such as constant terms of automorphic forms.

## Main definitions

* `TauCeti.gradedLevi`, `TauCeti.gradedNilradical` and `TauCeti.gradedOppositeParabolic`: the
  subalgebras `𝔪`, `𝔫` and `𝔪 ⊕ 𝔫⁻`.
* `TauCeti.gradedLeviProj`: the projection `𝔪 ⊕ 𝔫⁻ → 𝔪`.
* `TauCeti.gradedLeviProjection` and `TauCeti.gradedCenterHom`: the Harish-Chandra projection
  `U(𝔤) → U(𝔪)` and the Harish-Chandra homomorphism `Z(U(𝔤)) → Z(U(𝔪))`.

## Main results

* `TauCeti.isCompl_gradedNilradical_gradedOppositeParabolic`: `𝔤 = 𝔫 ⊕ (𝔪 ⊕ 𝔫⁻)`.
* `TauCeti.mem_gradedLevi_iff_lie_eq_zero`: `𝔪` is the centralizer of a grading element.
* `TauCeti.apply_map_incl_gradedCenterHom`: `z` is congruent to its image modulo `𝔫 U(𝔤)`.
* `TauCeti.map_centralAction_eq_gradedCenterHom`: the action of the centre on `𝔫`-coinvariants.

## References

* J. Dixmier, *Enveloping Algebras*, AMS GSM 11 (1996), §7.4.
* W. Casselman and M. S. Osborne, *The `𝔫`-cohomology of representations with an infinitesimal
  character*, Compositio Math. 31 (1975).
-/

public section

namespace TauCeti

open _root_.LieAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-! ### The parabolic decomposition of a graded Lie algebra -/

section Subalgebras

section Bracket

variable (ℒ : ℤ → Submodule R L) [SetLike.GradedBracket ℒ ℒ]

/-- The **Levi subalgebra** of a `ℤ`-graded Lie algebra: its piece of degree zero. -/
abbrev gradedLevi : LieSubalgebra R L := signSubalgebra ℒ (AddMonoidHom.id ℤ) 0

/-- The **nilradical** of a `ℤ`-graded Lie algebra: the sum of its pieces of positive degree. -/
abbrev gradedNilradical : LieSubalgebra R L := signSubalgebra ℒ (AddMonoidHom.id ℤ) 1

/-- The **opposite parabolic subalgebra** of a `ℤ`-graded Lie algebra: the sum of its pieces of
degree at most zero. -/
def gradedOppositeParabolic : LieSubalgebra R L :=
  supportedLieSubalgebra ℒ
    { carrier := {n | n ≤ 0}
      add_mem' := fun ha hb ↦ by
        rw [Set.mem_ofPred_eq] at ha hb ⊢
        omega }

variable {ℒ}

theorem le_gradedOppositeParabolic {n : ℤ} (hn : n ≤ 0) :
    ℒ n ≤ (gradedOppositeParabolic ℒ).toSubmodule :=
  le_supportedLieSubalgebra ℒ (by simpa using hn)

/-- To prove a property closed under addition on the opposite parabolic subalgebra, it is enough to
prove it on the pieces of nonpositive degree. -/
theorem gradedOppositeParabolic_induction {motive : L → Prop}
    (mem : ∀ n ≤ 0, ∀ x ∈ ℒ n, motive x) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y)) {x : L}
    (hx : x ∈ gradedOppositeParabolic ℒ) : motive x := by
  rw [← LieSubalgebra.mem_toSubmodule, gradedOppositeParabolic,
    supportedLieSubalgebra_toSubmodule] at hx
  exact Submodule.iSup_induction _ (motive := motive) hx
    (fun n y hy ↦ mem n n.property y hy) zero add

/-- The Levi subalgebra is the piece of degree zero. -/
@[simp]
theorem mem_gradedLevi {x : L} : x ∈ gradedLevi ℒ ↔ x ∈ ℒ 0 := by
  rw [← LieSubalgebra.mem_toSubmodule, signSubalgebra_toSubmodule]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · refine (iSup_le fun n ↦ ?_ : _ ≤ ℒ 0) hx
    obtain ⟨n, hn⟩ := n
    obtain rfl : n = 0 := by simpa using hn
    exact le_rfl
  · exact Submodule.mem_iSup_of_mem ⟨0, by simp⟩ hx

theorem gradedLevi_le : gradedLevi ℒ ≤ gradedOppositeParabolic ℒ := fun _ hx ↦
  le_gradedOppositeParabolic le_rfl (mem_gradedLevi.1 hx)

/-- The Levi subalgebra normalizes the nilradical. -/
theorem lie_mem_gradedNilradical {m x : L} (hm : m ∈ gradedLevi ℒ) (hx : x ∈ gradedNilradical ℒ) :
    ⁅m, x⁆ ∈ gradedNilradical ℒ := by
  rw [← LieSubalgebra.mem_toSubmodule, signSubalgebra_toSubmodule] at hx ⊢
  refine Submodule.iSup_induction _ (motive := fun x ↦ ⁅m, x⁆ ∈ _) hx (fun n x hx ↦ ?_)
    (by simp) fun x y hx hy ↦ by simpa only [lie_add] using add_mem hx hy
  have := SetLike.GradedBracket.bracket_mem (mem_gradedLevi.1 hm) hx
  rw [zero_vadd] at this
  exact Submodule.mem_iSup_of_mem n this

end Bracket

variable (ℒ : ℤ → Submodule R L) [GradedLieAlgebra ℒ]

/-- A `ℤ`-graded Lie algebra is the direct sum of its nilradical and its opposite parabolic
subalgebra. -/
theorem isCompl_gradedNilradical_gradedOppositeParabolic :
    IsCompl (gradedNilradical ℒ).toSubmodule (gradedOppositeParabolic ℒ).toSubmodule := by
  refine ⟨Submodule.disjoint_def.2 fun x hA hB ↦ ?_, codisjoint_iff.2 ?_⟩
  · refine (DirectSum.decompose ℒ).injective (DFinsupp.ext fun n ↦ Subtype.ext ?_)
    rw [DirectSum.decompose_zero]
    rcases lt_or_ge 0 n with hn | hn
    · exact (mem_supportedLieSubalgebra_iff ℒ _ x).1 hB n (by simpa using hn)
    · refine (mem_signSubalgebra_iff ℒ _).1 hA n fun h ↦ ?_
      rw [sign_eq_one_iff] at h
      exact hn.not_gt h
  · rw [eq_top_iff, ← (DirectSum.Decomposition.isInternal ℒ).submodule_iSup_eq_top]
    refine iSup_le fun n ↦ ?_
    rcases lt_or_ge 0 n with hn | hn
    · have h := le_signSubalgebra ℒ (AddMonoidHom.id ℤ) n
      rw [AddMonoidHom.id_apply, sign_pos hn] at h
      exact h.trans le_sup_left
    · exact (le_gradedOppositeParabolic hn).trans le_sup_right

private theorem decompose_lie_zero {x y : L} (hx : x ∈ gradedOppositeParabolic ℒ)
    (hy : y ∈ gradedOppositeParabolic ℒ) :
    (DirectSum.decompose ℒ ⁅x, y⁆ 0 : L) =
      ⁅(DirectSum.decompose ℒ x 0 : L), (DirectSum.decompose ℒ y 0 : L)⁆ := by
  refine gradedOppositeParabolic_induction
    (motive := fun x ↦ (DirectSum.decompose ℒ ⁅x, y⁆ 0 : L) =
      ⁅(DirectSum.decompose ℒ x 0 : L), (DirectSum.decompose ℒ y 0 : L)⁆)
    (fun n hn x hx ↦ ?_) (by simp) (fun x x' h h' ↦ by simp [h, h']) hx
  refine gradedOppositeParabolic_induction
    (motive := fun y ↦ (DirectSum.decompose ℒ ⁅x, y⁆ 0 : L) =
      ⁅(DirectSum.decompose ℒ x 0 : L), (DirectSum.decompose ℒ y 0 : L)⁆)
    (fun m hm y hy ↦ ?_) (by simp) (fun y y' h h' ↦ by simp [h, h']) hy
  have hxy : ⁅x, y⁆ ∈ ℒ (n + m) := SetLike.GradedBracket.bracket_mem hx hy
  rcases hn.eq_or_lt with rfl | hn
  · rcases hm.eq_or_lt with rfl | hm
    · rw [zero_add] at hxy
      rw [DirectSum.decompose_of_mem_same ℒ hxy, DirectSum.decompose_of_mem_same ℒ hx,
        DirectSum.decompose_of_mem_same ℒ hy]
    · rw [DirectSum.decompose_of_mem_ne ℒ hxy (by omega), DirectSum.decompose_of_mem_ne ℒ hy hm.ne,
        lie_zero]
  · rw [DirectSum.decompose_of_mem_ne ℒ hxy (by omega), DirectSum.decompose_of_mem_ne ℒ hx hn.ne,
      zero_lie]

/-- The projection of the opposite parabolic subalgebra onto the Levi subalgebra, which takes the
component of degree zero. -/
def gradedLeviProj : gradedOppositeParabolic ℒ →ₗ⁅R⁆ gradedLevi ℒ where
  toFun x := ⟨DirectSum.decompose ℒ (x : L) 0, mem_gradedLevi.2 (SetLike.coe_mem _)⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' r x := Subtype.ext (by simp [DirectSum.smul_apply])
  map_lie' {x y} := Subtype.ext (decompose_lie_zero ℒ x.property y.property)

/-- The projection onto the Levi subalgebra takes the component of degree zero. -/
@[simp]
theorem coe_gradedLeviProj (x : gradedOppositeParabolic ℒ) :
    (gradedLeviProj ℒ x : L) = DirectSum.decompose ℒ (x : L) 0 :=
  (rfl)

/-- The projection onto the Levi subalgebra is the identity on the Levi subalgebra. -/
@[simp]
theorem gradedLeviProj_inclusion (m : gradedLevi ℒ) :
    gradedLeviProj ℒ (LieSubalgebra.inclusion gradedLevi_le m) = m :=
  Subtype.ext (DirectSum.decompose_of_mem_same ℒ (mem_gradedLevi.1 m.property))

end Subalgebras

/-! ### The Harish-Chandra homomorphism -/

section HarishChandra

open _root_.TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Let `A` be an algebra and `s` an endomorphism of `A` whose values have degree zero for the
grading by the integral eigenvalues of `ad a`. If `x - s x` is a sum of elements of negative degree
for generators `x`, then `s` fixes every element commuting with `a`. -/
private theorem apply_eq_self_of_lie_eq_zero {K A : Type*} [Field K] [CharZero K] [Ring A]
    [Algebra K A] {a : A} (s : A →ₐ[K] A) {S : Set A} (hS : Algebra.adjoin K S = ⊤)
    (h0 : ∀ x ∈ S, ⁅a, s x⁆ = 0)
    (hneg : ∀ x ∈ S, x - s x ∈ ⨆ n : {n : ℤ // n < 0}, (ad K A a).eigenspace ((n : ℤ) : K))
    {u : A} (hu : ⁅a, u⁆ = 0) : s u = u := by
  let E (c : K) := (ad K A a).eigenspace c
  let N := ⨆ n : {n : ℤ // n < 0}, E ((n : ℤ) : K)
  have hE0 {x : A} : x ∈ E 0 ↔ ⁅a, x⁆ = 0 := by
    rw [Module.End.mem_eigenspace_iff, zero_smul, ad_apply]
  have hle (n : ℤ) (hn : n < 0) : E n ≤ N :=
    le_iSup (fun n : {n : ℤ // n < 0} ↦ E ((n : ℤ) : K)) ⟨n, hn⟩
  have hmul (c d : K) : E c * E d ≤ E (c + d) := eigenspace_ad_mul_le _ _ _
  have hNN : N * N ≤ N := by
    simp only [N, Submodule.iSup_mul, Submodule.mul_iSup]
    refine iSup_le fun m ↦ iSup_le fun n ↦ (hmul _ _).trans ?_
    rw [← Int.cast_add]
    exact hle _ (by have := m.property; have := n.property; omega)
  have hN0 : N * E 0 ≤ N := by
    simp only [N, Submodule.iSup_mul]
    refine iSup_le fun n ↦ (hmul _ _).trans ?_
    rw [add_zero]
    exact hle _ n.property
  have h0N : E 0 * N ≤ N := by
    simp only [N, Submodule.mul_iSup]
    refine iSup_le fun n ↦ (hmul _ _).trans ?_
    rw [zero_add]
    exact hle _ n.property
  have key (v : A) : s v ∈ E 0 ∧ v - s v ∈ N := by
    refine Algebra.adjoin_induction (p := fun v _ ↦ s v ∈ E 0 ∧ v - s v ∈ N)
      (fun x hx ↦ ⟨hE0.2 (h0 x hx), hneg x hx⟩) (fun r ↦ ?_) (fun x y _ _ hx hy ↦ ?_)
      (fun x y _ _ hx hy ↦ ?_) (hS ▸ Algebra.mem_top : v ∈ Algebra.adjoin K S)
    · refine ⟨hE0.2 ?_, by simp⟩
      rw [AlgHom.commutes, Ring.lie_def, Algebra.commutes, sub_self]
    · rw [map_add, add_sub_add_comm]
      exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
    · have hxy : x * y - s (x * y) = (x - s x) * (y - s y) + (x - s x) * s y + s x * (y - s y) := by
        rw [map_mul]
        noncomm_ring
      rw [hxy, map_mul]
      refine ⟨?_, add_mem (add_mem (hNN (Submodule.mul_mem_mul hx.2 hy.2))
        (hN0 (Submodule.mul_mem_mul hx.2 hy.1))) (h0N (Submodule.mul_mem_mul hx.1 hy.2))⟩
      simpa using hmul 0 0 (Submodule.mul_mem_mul hx.1 hy.1)
  have hd : Disjoint (E 0) N := by
    refine (Module.End.eigenspaces_iSupIndep _ (0 : K)).mono_right (iSup_le fun n ↦ ?_)
    exact le_iSup₂_of_le ((n : ℤ) : K) (by exact_mod_cast n.property.ne) le_rfl
  exact (sub_eq_zero.1 (Submodule.disjoint_def.1 hd _ (sub_mem (hE0.2 hu) (key u).1)
    (key u).2)).symm

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (ℒ : ℤ → Submodule K L)
  [GradedLieAlgebra ℒ]

local notation "U" => _root_.UniversalEnvelopingAlgebra K
local notation "ιᵤ" => _root_.UniversalEnvelopingAlgebra.ι K

/-- Every element of the Levi subalgebra lifts to an element of the opposite parabolic subalgebra
which normalizes the nilradical, namely itself. -/
theorem exists_gradedLeviProj_eq (m : gradedLevi ℒ) :
    ∃ b : gradedOppositeParabolic ℒ, gradedLeviProj ℒ b = m ∧
      ∀ x ∈ gradedNilradical ℒ, ⁅(b : L), x⁆ ∈ gradedNilradical ℒ :=
  ⟨LieSubalgebra.inclusion gradedLevi_le m, gradedLeviProj_inclusion ℒ m, fun _ hx ↦
    lie_mem_gradedNilradical m.property hx⟩

/-- **The Harish-Chandra projection of a graded Lie algebra** `U(𝔤) → U(𝔪)`, for `𝔤` graded by `ℤ`
with Levi subalgebra `𝔪` of degree zero, nilradical `𝔫` of positive degrees and opposite nilradical
`𝔫⁻` of negative degrees: the projection along `𝔫 U(𝔤) + U(𝔤) 𝔫⁻`. -/
noncomputable def gradedLeviProjection : U L →ₗ[K] U (gradedLevi ℒ) :=
  parabolicProjection (isCompl_gradedNilradical_gradedOppositeParabolic ℒ) (gradedLeviProj ℒ)

/-- **The Harish-Chandra homomorphism of a graded Lie algebra** `Z(U(𝔤)) → Z(U(𝔪))`, the restriction
of `TauCeti.gradedLeviProjection` to the centres, without a `ρ`-shift. -/
noncomputable def gradedCenterHom :
    Subalgebra.center K (U L) →ₐ[K] Subalgebra.center K (U (gradedLevi ℒ)) :=
  parabolicCenterHom (isCompl_gradedNilradical_gradedOppositeParabolic ℒ) (gradedLeviProj ℒ)
    (exists_gradedLeviProj_eq ℒ)

/-- The Harish-Chandra homomorphism is the restriction of the Harish-Chandra projection. -/
@[simp]
theorem coe_gradedCenterHom (z : Subalgebra.center K (U L)) :
    (gradedCenterHom ℒ z : U (gradedLevi ℒ)) = gradedLeviProjection ℒ z :=
  coe_parabolicCenterHom_apply _ _ _ z

/-- The Harish-Chandra homomorphism of a graded Lie algebra is the relative Harish-Chandra
homomorphism of its parabolic decomposition. -/
theorem gradedCenterHom_def :
    gradedCenterHom ℒ = parabolicCenterHom (isCompl_gradedNilradical_gradedOppositeParabolic ℒ)
      (gradedLeviProj ℒ) (exists_gradedLeviProj_eq ℒ) :=
  (rfl)

/-- The symbol map `𝔤 → 𝔪` of the parabolic decomposition is the identity on `𝔪`. -/
@[simp]
theorem parabolicSymbolMap_gradedLeviProj_coe (m : gradedLevi ℒ) :
    parabolicSymbolMap (isCompl_gradedNilradical_gradedOppositeParabolic ℒ) (gradedLeviProj ℒ)
      (m : L) = m :=
  (parabolicSymbolMap_coe _ _ (LieSubalgebra.inclusion gradedLevi_le m)).trans
    (gradedLeviProj_inclusion ℒ m)

/-- The symbol map `𝔤 → 𝔪` of the parabolic decomposition is `𝔪`-equivariant. -/
theorem parabolicSymbolMap_gradedLeviProj_lie (m : gradedLevi ℒ) (x : L) :
    parabolicSymbolMap (isCompl_gradedNilradical_gradedOppositeParabolic ℒ) (gradedLeviProj ℒ)
      ⁅(m : L), x⁆ = ⁅m, parabolicSymbolMap
        (isCompl_gradedNilradical_gradedOppositeParabolic ℒ) (gradedLeviProj ℒ) x⁆ := by
  have h := parabolicSymbolMap_lie (isCompl_gradedNilradical_gradedOppositeParabolic ℒ)
    (gradedLeviProj ℒ) (b := LieSubalgebra.inclusion gradedLevi_le m)
    (fun _ hx ↦ lie_mem_gradedNilradical m.property hx) x
  rwa [gradedLeviProj_inclusion] at h

variable {ℒ} [CharZero K] {h : L} (hh : ∀ n : ℤ, ∀ x ∈ ℒ n, ⁅h, x⁆ = (n : K) • x)

include hh

/-- The pieces of the grading are the eigenspaces of the grading element. -/
theorem lie_eq_smul_iff_mem {n : ℤ} {x : L} : ⁅h, x⁆ = (n : K) • x ↔ x ∈ ℒ n := by
  refine ⟨fun hx ↦ ?_, hh n x⟩
  have hcomp (m : ℤ) (y : L) : (DirectSum.decompose ℒ ⁅h, y⁆ m : L) =
      (m : K) • (DirectSum.decompose ℒ y m : L) := by
    induction y using DirectSum.Decomposition.inductionOn ℒ with
    | zero => simp
    | @homogeneous i y =>
      rw [hh i y y.property, DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
      rcases eq_or_ne i m with rfl | him
      · rfl
      · rw [DirectSum.decompose_of_mem_ne ℒ y.property him, smul_zero, smul_zero]
    | add y z hy hz => simp [hy, hz]
  classical
  rw [← DirectSum.sum_support_decompose ℒ x]
  refine sum_mem fun m _ ↦ ?_
  have hm := hcomp m x
  rw [hx, DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul, ← sub_eq_zero,
    ← sub_smul, smul_eq_zero, sub_eq_zero, Int.cast_inj] at hm
  rcases hm with rfl | hm
  · exact SetLike.coe_mem _
  · rw [hm]
    exact zero_mem _

/-- The Levi subalgebra is the centralizer of the grading element. -/
theorem mem_gradedLevi_iff_lie_eq_zero {x : L} : x ∈ gradedLevi ℒ ↔ ⁅h, x⁆ = 0 := by
  rw [mem_gradedLevi, ← lie_eq_smul_iff_mem hh, Int.cast_zero, zero_smul]

/-- An element of `U(𝔪 ⊕ 𝔫⁻)` which commutes with the grading element lies in `U(𝔪)`. -/
private theorem map_inclusion_gradedLeviProj (h' : gradedOppositeParabolic ℒ) (hh' : (h' : L) = h)
    {u : U (gradedOppositeParabolic ℒ)} (hu : ⁅ιᵤ h', u⁆ = 0) :
    map K (LieSubalgebra.inclusion gradedLevi_le) (map K (gradedLeviProj ℒ) u) = u := by
  refine apply_eq_self_of_lie_eq_zero (a := ιᵤ h')
    ((map K (LieSubalgebra.inclusion gradedLevi_le)).comp (map K (gradedLeviProj ℒ)))
    (adjoin_range_ι K _) ?_ ?_ hu
  · rintro _ ⟨x, rfl⟩
    rw [AlgHom.comp_apply, map_ι, map_ι, ← LieHom.map_lie]
    have : ⁅h', LieSubalgebra.inclusion gradedLevi_le (gradedLeviProj ℒ x)⁆ = 0 := Subtype.ext <| by
      simpa [hh'] using (mem_gradedLevi_iff_lie_eq_zero hh).1 (gradedLeviProj ℒ x).property
    rw [this, map_zero]
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    rw [AlgHom.comp_apply, map_ι, map_ι, ← map_sub]
    -- it suffices to treat homogeneous elements of degree at most zero
    let N := ⨆ n : {n : ℤ // n < 0},
      (ad K (U (gradedOppositeParabolic ℒ)) (ιᵤ h')).eigenspace ((n : ℤ) : K)
    let φ : gradedOppositeParabolic ℒ →ₗ[K] U (gradedOppositeParabolic ℒ) :=
      (ιᵤ : gradedOppositeParabolic ℒ →ₗ⁅K⁆ _).toLinearMap ∘ₗ
        (LinearMap.id - ((LieSubalgebra.inclusion gradedLevi_le).comp (gradedLeviProj ℒ) :
          gradedOppositeParabolic ℒ →ₗ[K] gradedOppositeParabolic ℒ))
    suffices H : ∃ hx : x ∈ gradedOppositeParabolic ℒ, φ ⟨x, hx⟩ ∈ N from H.choose_spec
    refine gradedOppositeParabolic_induction
      (motive := fun x ↦ ∃ hx : x ∈ gradedOppositeParabolic ℒ, φ ⟨x, hx⟩ ∈ N)
      (fun n hn x hx ↦ ⟨le_gradedOppositeParabolic hn hx, ?_⟩) ⟨zero_mem _, ?_⟩
      (fun x y ⟨hx, hx'⟩ ⟨hy, hy'⟩ ↦ ⟨add_mem hx hy, ?_⟩) hx
    · rcases hn.eq_or_lt with rfl | hn
      · have hx0 : φ ⟨x, le_gradedOppositeParabolic hn hx⟩ = ιᵤ 0 := congrArg ιᵤ <|
          sub_eq_zero.2 (Subtype.ext (DirectSum.decompose_of_mem_same ℒ hx).symm)
        rw [hx0, map_zero]
        exact zero_mem _
      · have hx0 : φ ⟨x, le_gradedOppositeParabolic hn.le hx⟩ =
            ιᵤ ⟨x, le_gradedOppositeParabolic hn.le hx⟩ := congrArg ιᵤ <|
          sub_eq_self.2 (Subtype.ext (DirectSum.decompose_of_mem_ne ℒ hx hn.ne))
        rw [hx0]
        refine Submodule.mem_iSup_of_mem ⟨n, hn⟩ ?_
        rw [Module.End.mem_eigenspace_iff, ad_apply, ← LieHom.map_lie, ← map_smul]
        exact congrArg _ (Subtype.ext (by simpa [hh'] using hh n x hx))
    · exact (map_zero φ).symm ▸ zero_mem N
    · exact (map_add φ ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ add_mem hx' hy'

/-- **The defining congruence of the Harish-Chandra homomorphism**, `z ≡ μ(z)` modulo `𝔫 U(𝔤)`: a
linear map on `U(𝔤)` which vanishes on `𝔫 U(𝔤)` takes the same value at a central element `z` and at
its image in `U(𝔪)`. Here the grading of `𝔤` is given by the eigenvalues of `ad h`. -/
theorem apply_map_incl_gradedCenterHom {P : Type*} [AddCommGroup P] [Module K P]
    (f : U L →ₗ[K] P) (hf : ∀ x ∈ gradedNilradical ℒ, ∀ u, f (ιᵤ x * u) = 0)
    (z : Subalgebra.center K (U L)) :
    f (map K (gradedLevi ℒ).incl (gradedCenterHom ℒ z)) = f z := by
  have hAB := isCompl_gradedNilradical_gradedOppositeParabolic ℒ
  rw [coe_gradedCenterHom, gradedLeviProjection, ← map_parabolicProjection_id,
    ← apply_map_incl_parabolicProjection_id hAB f hf z, ← map_incl_comp_map_inclusion K
      (gradedLevi_le (ℒ := ℒ)), AlgHom.comp_apply]
  have hm : h ∈ gradedLevi ℒ := (mem_gradedLevi_iff_lie_eq_zero hh).2 (lie_self h)
  let h' : gradedOppositeParabolic ℒ := ⟨h, gradedLevi_le hm⟩
  rw [map_inclusion_gradedLeviProj hh h' rfl]
  have h1 := parabolicProjection_ι_coe_mul hAB LieHom.id (b := h')
    (fun x hx ↦ lie_mem_gradedNilradical hm hx) z
  have h2 := parabolicProjection_mul_map_incl hAB LieHom.id (z : U L) (ιᵤ h')
  rw [map_ι, map_ι, LieSubalgebra.coe_incl, ← Subalgebra.mem_center_iff.1 z.property, h1] at h2
  rw [Ring.lie_def, sub_eq_zero]
  exact h2

/-- **The centre acts through the Harish-Chandra homomorphism on `𝔫`-coinvariants.** Let
`r : V → W` be a linear map from a `𝔤`-module to an `𝔪`-module which intertwines the actions of `𝔪`
and kills `𝔫 V`. Then `r` intertwines the action of `z ∈ Z(U(𝔤))` with that of its image in
`Z(U(𝔪))`. -/
theorem map_centralAction_eq_gradedCenterHom {V W : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [AddCommGroup W] [Module K W]
    [LieRingModule (gradedLevi ℒ) W] [LieModule K (gradedLevi ℒ) W] {r : V →ₗ[K] W}
    (hr : ∀ x ∈ gradedNilradical ℒ, ∀ v, r ⁅x, v⁆ = 0)
    (hr' : ∀ (m : gradedLevi ℒ) (v : V), r ⁅(m : L), v⁆ = ⁅m, r v⁆)
    (z : Subalgebra.center K (U L)) (v : V) :
    r (centralAction K L V z v) =
      centralAction K (gradedLevi ℒ) W (gradedCenterHom ℒ z) (r v) := by
  have h := apply_map_incl_gradedCenterHom hh (r ∘ₗ (representation K L V).toLinearMap.flip v)
    (fun x hx u ↦ by simpa using hr x hx (representation K L V u v)) z
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply] at h
  rw [centralAction_apply, centralAction_apply, ← h]
  let r' : V →ₗ⁅K, gradedLevi ℒ⁆ W := { r with map_lie' := fun {m v} ↦ hr' m v }
  exact (congrArg r (_root_.UniversalEnvelopingAlgebra.map_representation_of_map_lie
    (gradedLevi ℒ).incl (LinearMap.id : V →ₗ[K] V) (by simp) _ v).symm).trans
      (map_representation K _ V W r' _ v)

end HarishChandra

end TauCeti
