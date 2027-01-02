/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Sign
public import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Reductive.Centralizer
import TauCeti.LinearAlgebra.Eigenspace.IntCast
import TauCeti.Order.SupIndep

/-!
# The parabolic decomposition of a graded Lie algebra

Let `𝔤` be a Lie algebra graded by `ℤ`. Its pieces of nonnegative degree form a subalgebra
`𝔤_{≥0} = 𝔪 ⊕ 𝔫`, where `𝔪` is the piece of degree zero and `𝔫` the sum of the pieces of positive
degree. With the sum `𝔫⁻` of the pieces of negative degree, `𝔤 = 𝔫 ⊕ (𝔪 ⊕ 𝔫⁻)`. Every parabolic
subalgebra of a reductive Lie algebra, with a choice of Levi factor, arises in this way as `𝔪 ⊕ 𝔫`:
the grading is given by the eigenvalues of `ad h` for a suitable element `h` of the centre of `𝔪`.

A grading element is an `h` with `⁅h, x⁆ = n x` for `x` of degree `n`. If `𝔤` has no additive
torsion, the pieces are then the eigenspaces of `ad h`, and `𝔪` is the centralizer of `h`. If
moreover `𝔤` is reductive, finite-dimensional over a field of characteristic zero, then so is `𝔪`.

## Main definitions

* `TauCeti.gradedLevi`, `TauCeti.gradedNilradical` and `TauCeti.gradedOppositeParabolic`: the
  subalgebras `𝔪`, `𝔫` and `𝔪 ⊕ 𝔫⁻`.
* `TauCeti.gradedLeviProj`: the projection `𝔪 ⊕ 𝔫⁻ → 𝔪`, a homomorphism of Lie algebras.

## Main results

* `TauCeti.isCompl_gradedNilradical_gradedOppositeParabolic`: `𝔤 = 𝔫 ⊕ (𝔪 ⊕ 𝔫⁻)`.
* `TauCeti.lie_eq_smul_iff_mem`: the pieces are the eigenspaces of a grading element.
* `TauCeti.mem_gradedLevi_iff_lie_eq_zero`: `𝔪` is the centralizer of a grading element.
* `TauCeti.hasCentralRadical_gradedLevi`: if `𝔤` is reductive, then so is `𝔪`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 7–9, Chapter VIII, §3, for parabolic
  subalgebras.
-/

public section

namespace TauCeti

open _root_.LieAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

section Bracket

variable (ℒ : ℤ → Submodule R L) [SetLike.GradedBracket ℒ ℒ]

/-- The **Levi factor** `𝔤₀` of the parabolic subalgebra `𝔤_{≥0}` of a `ℤ`-graded Lie algebra: the
piece of degree zero. -/
def gradedLevi : LieSubalgebra R L := signSubalgebra ℒ (AddMonoidHom.id ℤ) 0

/-- The Levi factor is the subalgebra of the pieces whose degree has sign zero. -/
theorem gradedLevi_def : gradedLevi ℒ = signSubalgebra ℒ (AddMonoidHom.id ℤ) 0 :=
  (rfl)

/-- The **nilradical** `𝔤_{>0}` of the parabolic subalgebra `𝔤_{≥0}` of a `ℤ`-graded Lie algebra:
the sum of the pieces of positive degree. -/
def gradedNilradical : LieSubalgebra R L := signSubalgebra ℒ (AddMonoidHom.id ℤ) 1

/-- The nilradical is the subalgebra of the pieces whose degree has sign one. -/
theorem gradedNilradical_def : gradedNilradical ℒ = signSubalgebra ℒ (AddMonoidHom.id ℤ) 1 :=
  (rfl)

/-- The **opposite parabolic subalgebra** `𝔤_{≤0}` of a `ℤ`-graded Lie algebra: the sum of the
pieces of degree at most zero. -/
def gradedOppositeParabolic : LieSubalgebra R L :=
  supportedLieSubalgebra ℒ
    { carrier := {n | n ≤ 0}
      add_mem' := fun ha hb ↦ by
        rw [Set.mem_ofPred_eq] at ha hb ⊢
        omega }

/-- The underlying module of the Levi factor is the piece of degree zero. -/
@[simp]
theorem gradedLevi_toSubmodule : (gradedLevi ℒ).toSubmodule = ℒ 0 := by
  simp [gradedLevi, iSup_subtype, sign_eq_zero_iff]

/-- The underlying module of the nilradical is the sum of the pieces of positive degree. -/
@[simp]
theorem gradedNilradical_toSubmodule :
    (gradedNilradical ℒ).toSubmodule = ⨆ n : {n : ℤ // 0 < n}, ℒ n := by
  simp only [gradedNilradical, signSubalgebra_toSubmodule, iSup_subtype, AddMonoidHom.id_apply,
    sign_eq_one_iff]

/-- The underlying module of the opposite parabolic subalgebra is the sum of the pieces of degree at
most zero. -/
@[simp]
theorem gradedOppositeParabolic_toSubmodule :
    (gradedOppositeParabolic ℒ).toSubmodule = ⨆ n : {n : ℤ // n ≤ 0}, ℒ n := by
  simp only [gradedOppositeParabolic, supportedLieSubalgebra_toSubmodule, iSup_subtype,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]

variable {ℒ}

/-- The pieces of positive degree lie in the nilradical. -/
theorem le_gradedNilradical {n : ℤ} (hn : 0 < n) : ℒ n ≤ (gradedNilradical ℒ).toSubmodule := by
  rw [gradedNilradical_toSubmodule]
  exact le_iSup (fun n : {n : ℤ // 0 < n} ↦ ℒ n) ⟨n, hn⟩

/-- The pieces of degree at most zero lie in the opposite parabolic subalgebra. -/
theorem le_gradedOppositeParabolic {n : ℤ} (hn : n ≤ 0) :
    ℒ n ≤ (gradedOppositeParabolic ℒ).toSubmodule :=
  le_supportedLieSubalgebra ℒ hn

/-- The opposite parabolic subalgebra is the smallest Lie subalgebra containing the pieces of degree
at most zero. -/
theorem gradedOppositeParabolic_le_iff {K : LieSubalgebra R L} :
    gradedOppositeParabolic ℒ ≤ K ↔ ∀ n ≤ 0, ℒ n ≤ K.toSubmodule := by
  simp only [gradedOppositeParabolic, supportedLieSubalgebra_le_iff, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq]

/-- To prove a property closed under addition on the nilradical, it is enough to prove it on the
pieces of positive degree. -/
@[elab_as_elim]
theorem gradedNilradical_induction {motive : ∀ x, x ∈ gradedNilradical ℒ → Prop}
    (mem : ∀ n (hn : 0 < n) x (hx : x ∈ ℒ n), motive x (le_gradedNilradical hn hx))
    (zero : motive 0 (zero_mem _))
    (add : ∀ x y hx hy, motive x hx → motive y hy → motive (x + y) (add_mem hx hy)) {x : L}
    (hx : x ∈ gradedNilradical ℒ) : motive x hx :=
  signSubalgebra_induction (motive := motive) (fun n hn ↦ mem n (sign_eq_one_iff.1 hn)) zero add hx

/-- To prove a property closed under addition on the opposite parabolic subalgebra, it is enough to
prove it on the pieces of nonpositive degree. -/
@[elab_as_elim]
theorem gradedOppositeParabolic_induction
    {motive : ∀ x, x ∈ gradedOppositeParabolic ℒ → Prop}
    (mem : ∀ n (hn : n ≤ 0) x (hx : x ∈ ℒ n), motive x (le_gradedOppositeParabolic hn hx))
    (zero : motive 0 (zero_mem _))
    (add : ∀ x y hx hy, motive x hx → motive y hy → motive (x + y) (add_mem hx hy)) {x : L}
    (hx : x ∈ gradedOppositeParabolic ℒ) : motive x hx :=
  supportedLieSubalgebra_induction (motive := motive) mem zero add hx

/-- The Levi factor is the piece of degree zero. -/
@[simp]
theorem mem_gradedLevi {x : L} : x ∈ gradedLevi ℒ ↔ x ∈ ℒ 0 := by
  rw [← LieSubalgebra.mem_toSubmodule, gradedLevi_toSubmodule]

/-- The Levi factor lies in the opposite parabolic subalgebra. -/
theorem gradedLevi_le_gradedOppositeParabolic : gradedLevi ℒ ≤ gradedOppositeParabolic ℒ :=
  fun _ hx ↦ le_gradedOppositeParabolic le_rfl (mem_gradedLevi.1 hx)

/-- The Levi factor normalizes the nilradical. -/
theorem lie_mem_gradedNilradical {m x : L} (hm : m ∈ gradedLevi ℒ) (hx : x ∈ gradedNilradical ℒ) :
    ⁅m, x⁆ ∈ gradedNilradical ℒ := by
  induction hx using gradedNilradical_induction with
  | mem n hn x hx =>
    have := SetLike.GradedBracket.bracket_mem (mem_gradedLevi.1 hm) hx
    rw [zero_vadd] at this
    exact le_gradedNilradical hn this
  | zero => simp
  | add x y _ _ hx hy => simpa only [lie_add] using add_mem hx hy

end Bracket

section Decomposition

variable (ℒ : ℤ → Submodule R L) [GradedLieAlgebra ℒ]

/-- An element lies in the nilradical exactly when its components of degree at most zero vanish. -/
theorem mem_gradedNilradical_iff {x : L} :
    x ∈ gradedNilradical ℒ ↔ ∀ n ≤ 0, (DirectSum.decompose ℒ x n : L) = 0 := by
  simp only [gradedNilradical, mem_signSubalgebra_iff, AddMonoidHom.id_apply, ne_eq,
    sign_eq_one_iff, not_lt]

/-- An element lies in the opposite parabolic subalgebra exactly when its components of positive
degree vanish. -/
theorem mem_gradedOppositeParabolic_iff {x : L} :
    x ∈ gradedOppositeParabolic ℒ ↔ ∀ n, 0 < n → (DirectSum.decompose ℒ x n : L) = 0 := by
  simp only [gradedOppositeParabolic, mem_supportedLieSubalgebra_iff, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, not_le]

/-- A `ℤ`-graded Lie algebra is the direct sum of the nilradical `𝔤_{>0}` and the opposite parabolic
subalgebra `𝔤_{≤0}`. -/
theorem isCompl_gradedNilradical_gradedOppositeParabolic :
    IsCompl (gradedNilradical ℒ).toSubmodule (gradedOppositeParabolic ℒ).toSubmodule := by
  have hint := DirectSum.Decomposition.isInternal ℒ
  simpa only [gradedNilradical_toSubmodule, gradedOppositeParabolic_toSubmodule, iSup_subtype,
    Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] using
    hint.submodule_iSupIndep.isCompl_biSup_biSup_compl hint.submodule_iSup_eq_top {n | 0 < n}

/-- On the opposite parabolic subalgebra, taking the component of degree zero commutes with the
bracket. -/
theorem decompose_lie_apply_zero_of_mem_gradedOppositeParabolic {x y : L}
    (hx : x ∈ gradedOppositeParabolic ℒ) (hy : y ∈ gradedOppositeParabolic ℒ) :
    (DirectSum.decompose ℒ ⁅x, y⁆ 0 : L) =
      ⁅(DirectSum.decompose ℒ x 0 : L), (DirectSum.decompose ℒ y 0 : L)⁆ := by
  induction hx using gradedOppositeParabolic_induction with
  | zero => simp
  | add x x' _ _ h h' => simp [h, h']
  | mem n hn x hx =>
    induction hy using gradedOppositeParabolic_induction with
    | zero => simp
    | add y y' _ _ h h' => simp [h, h']
    | mem m hm y hy =>
      have hxy : ⁅x, y⁆ ∈ ℒ (n + m) := SetLike.GradedBracket.bracket_mem hx hy
      rcases hn.eq_or_lt with rfl | hn
      · rcases hm.eq_or_lt with rfl | hm
        · rw [zero_add] at hxy
          rw [DirectSum.decompose_of_mem_same ℒ hxy, DirectSum.decompose_of_mem_same ℒ hx,
            DirectSum.decompose_of_mem_same ℒ hy]
        · rw [DirectSum.decompose_of_mem_ne ℒ hxy (by omega),
            DirectSum.decompose_of_mem_ne ℒ hy hm.ne, lie_zero]
      · rw [DirectSum.decompose_of_mem_ne ℒ hxy (by omega),
          DirectSum.decompose_of_mem_ne ℒ hx hn.ne, zero_lie]

/-- The projection of the opposite parabolic subalgebra onto the Levi factor, which takes the
component of degree zero. -/
def gradedLeviProj : gradedOppositeParabolic ℒ →ₗ⁅R⁆ gradedLevi ℒ where
  toFun x := ⟨DirectSum.decompose ℒ (x : L) 0, mem_gradedLevi.2 (SetLike.coe_mem _)⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' r x := Subtype.ext (by simp [DirectSum.smul_apply])
  map_lie' {x y} := Subtype.ext
    (decompose_lie_apply_zero_of_mem_gradedOppositeParabolic ℒ x.property y.property)

/-- The projection onto the Levi factor takes the component of degree zero. -/
@[simp]
theorem coe_gradedLeviProj (x : gradedOppositeParabolic ℒ) :
    (gradedLeviProj ℒ x : L) = DirectSum.decompose ℒ (x : L) 0 :=
  (rfl)

/-- The projection onto the Levi factor is the identity on the Levi factor. -/
@[simp]
theorem gradedLeviProj_inclusion (m : gradedLevi ℒ) :
    gradedLeviProj ℒ (LieSubalgebra.inclusion gradedLevi_le_gradedOppositeParabolic m) = m :=
  Subtype.ext (DirectSum.decompose_of_mem_same ℒ (mem_gradedLevi.1 m.property))

/-- The projection onto the Levi factor is a retraction of the inclusion of the Levi factor. -/
@[simp]
theorem gradedLeviProj_comp_inclusion :
    (gradedLeviProj ℒ).comp (LieSubalgebra.inclusion gradedLevi_le_gradedOppositeParabolic) =
      LieHom.id :=
  LieHom.ext (gradedLeviProj_inclusion ℒ)

/-- The projection onto the Levi factor vanishes on the pieces of negative degree. -/
theorem gradedLeviProj_of_mem_of_neg {n : ℤ} (hn : n < 0) {x : L} (hx : x ∈ ℒ n) :
    gradedLeviProj ℒ ⟨x, le_gradedOppositeParabolic hn.le hx⟩ = 0 :=
  Subtype.ext (by simp [DirectSum.decompose_of_mem_ne ℒ hx hn.ne])

end Decomposition

/-! ### Grading elements -/

section GradingElement

variable {ℒ : ℤ → Submodule R L} {h : L}
  (hh : ∀ n : ℤ, ∀ x ∈ ℒ n, ⁅h, x⁆ = (n : R) • x)

include hh

section TorsionFree

variable [HasUniqueDiv L]

/-- If `L` has no additive torsion, the pieces of the grading are the eigenspaces of the grading
element. -/
theorem lie_eq_smul_iff_mem [DirectSum.Decomposition ℒ] {n : ℤ} {x : L} :
    ⁅h, x⁆ = (n : R) • x ↔ x ∈ ℒ n := by
  have hind : iSupIndep fun n : ℤ ↦ (ad R L h).eigenspace (n : R) :=
    (ad R L h).iSupIndep_eigenspace_intCast
  have heq := (hind.le_iff_eq_of_iSup_eq_top
    (DirectSum.Decomposition.isInternal ℒ).submodule_iSup_eq_top).1 fun n x hx ↦
      Module.End.mem_eigenspace_iff.2 (hh n x hx)
  rw [congrFun heq n, Module.End.mem_eigenspace_iff, ad_apply]

/-- If `L` has no additive torsion, the Levi factor is the centralizer of the grading element. -/
theorem mem_gradedLevi_iff_lie_eq_zero [GradedLieAlgebra ℒ] {x : L} :
    x ∈ gradedLevi ℒ ↔ ⁅h, x⁆ = 0 := by
  rw [mem_gradedLevi, ← lie_eq_smul_iff_mem hh, Int.cast_zero, zero_smul]

end TorsionFree

end GradingElement

section Reductive

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {ℒ : ℤ → Submodule K L}
  {h : L} (hh : ∀ n : ℤ, ∀ x ∈ ℒ n, ⁅h, x⁆ = (n : K) • x)

include hh

/-- A grading element acts semisimply. -/
theorem isSemisimple_ad_of_forall_lie_eq_smul [DirectSum.Decomposition ℒ] :
    (ad K L h).IsSemisimple := by
  refine isSemisimple_of_iSup_eigenspace_eq_top (eq_top_iff.2 ?_)
  rw [← (DirectSum.Decomposition.isInternal ℒ).submodule_iSup_eq_top]
  exact iSup_le fun n ↦ le_iSup_of_le (n : K) fun x hx ↦
    Module.End.mem_eigenspace_iff.2 (hh n x hx)

/-- Over a field of characteristic zero, if a finite-dimensional graded Lie algebra with a grading
element is reductive, then so is the Levi factor of its parabolic subalgebra of nonnegative
degrees. -/
theorem hasCentralRadical_gradedLevi [GradedLieAlgebra ℒ] [CharZero K] [FiniteDimensional K L]
    [HasCentralRadical K L] :
    HasCentralRadical K (gradedLevi ℒ) :=
  have : HasUniqueDiv L := .of_isTorsionFree K L
  hasCentralRadical_of_forall_mem_iff_lie_eq_zero (isSemisimple_ad_of_forall_lie_eq_smul hh) _
    fun _ ↦ mem_gradedLevi_iff_lie_eq_zero hh

end Reductive

end TauCeti
