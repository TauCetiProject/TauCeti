/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.Tactic.Linarith

/-!
# Uniform stabilization of truncation cohomology

We give the explicit bound in the stabilization step of Stacks Project, Lemma 21.23.7
(Tag 0D6M). We take the truncation triangles and the homological functors computing
cohomology on the members of the covers as input. The cohomological bounds on the
cohomology sheaves imply that the transitions induce isomorphisms in degrees `m - 1`
and `m` from the same stage on every member.
-/

public section

namespace TauCeti.CategoryTheory

open _root_.CategoryTheory Limits Pretriangulated

/-- A common stage for stabilization in degrees `m - 1` and `m`. The bound `b t`
controls the vanishing of the groups of total degree `t`. -/
def truncationCohomologyBound (b : ℤ → ℤ) (m : ℤ) : ℕ :=
  (1 + max (-m) (max (b (m - 1) - m) (max (b m - m - 1) (b (m + 1) - m - 2)))).toNat

example : truncationCohomologyBound (fun _ ↦ 0) 0 = 1 := by decide

example : truncationCohomologyBound (fun _ ↦ 0) (-3) = 4 := by decide

variable {D A : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Category* A] [Abelian A]

/-- Let `H j` be the degree `j` cohomology sheaf of a complex. The distinguished triangle
`T n` has first term `H (-n-1)[n+1]` and second map the transition from truncation
`K (n+1)` to `K n`. For each member `i` of the covers, `(F i).shift p` computes degree
`p` cohomology on that member. If the cohomology of `H j` there vanishes in degrees
`p > b (p+j)`, then both transitions are isomorphisms from `truncationCohomologyBound b m`
on. The proof uses the three adjacent groups of the long exact sequence. -/
theorem truncationCohomologyWindow {ι : Type*} (F : ι → D ⥤ A)
    [∀ i, (F i).IsHomological] [∀ i, (F i).ShiftSequence ℤ]
    (H : ℤ → D) (T : ℕ → Triangle D) (hT : ∀ n, T n ∈ distTriang D)
    (hobj : ∀ n, (T n).obj₁ ≅ (H (-(n : ℤ) - 1))⟦(n : ℤ) + 1⟧)
    (b : ℤ → ℤ) (m : ℤ)
    (hvan : ∀ i p j, b (p + j) < p → IsZero (((F i).shift p).obj (H j)))
    (n : ℕ) (hn : truncationCohomologyBound b m ≤ n) (i : ι) :
    IsIso (((F i).shift (m - 1)).map (T n).mor₂) ∧
      IsIso (((F i).shift m).map (T n).mor₂) := by
  have hb : 1 + max (-m) (max (b (m - 1) - m) (max (b m - m - 1) (b (m + 1) - m - 2)))
      ≤ (n : ℤ) := by
    unfold truncationCohomologyBound at hn
    omega
  have hz (t : ℤ) (ht : b t < (n : ℤ) + 1 + t) : IsZero (((F i).shift t).obj (T n).obj₁) := by
    have hv := hvan i ((n : ℤ) + 1 + t) (-(n : ℤ) - 1) (by
      rw [show (n : ℤ) + 1 + t + (-(n : ℤ) - 1) = t by omega]
      exact ht)
    exact hv.of_iso (((F i).shift t).mapIso (hobj n) ≪≫
      ((F i).shiftIso ((n : ℤ) + 1) t _ rfl).app _)
  have h₁ := hz (m - 1) (by omega)
  have h₂ := hz m (by omega)
  have h₃ := hz (m + 1) (by omega)
  have step (t : ℤ) (ha : IsZero (((F i).shift t).obj (T n).obj₁))
      (hc : IsZero (((F i).shift (t + 1)).obj (T n).obj₁)) :
      IsIso (((F i).shift t).map (T n).mor₂) := by
    have := ((F i).homologySequence_mono_shift_map_mor₂_iff _ (hT n) t).mpr
      (ha.eq_of_src _ _)
    have := ((F i).homologySequence_epi_shift_map_mor₂_iff _ (hT n) t (t + 1) rfl).mpr
      (hc.eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  exact ⟨step (m - 1) h₁ (by simpa using h₂), step m h₂ h₃⟩

end TauCeti.CategoryTheory

