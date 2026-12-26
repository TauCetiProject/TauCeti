/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.LaurentSeries.Completion

/-!
# Horizontal equations on jets of meromorphic germs

Compare two systems at zero by testing a rectangular horizontal map on arbitrary
meromorphic representatives of their jets. The precision of the residual takes
the lower order bounds of both the systems and the map into account.
-/

public section

open scoped LaurentSeries
open HahnSeries

namespace TauCeti.meromorphicGerms

variable {K : Type*} [NontriviallyNormedField K] (q : Kˣ) {b c : ℤ} {ι κ : Type*}
variable [Fintype ι] [Fintype κ]

/-- The formal horizontal equation holds exactly when it holds to every precision
on the meromorphic representatives. A common order bound `b` is used for the two systems
and an independent bound `c` for the rectangular horizontal map. -/
theorem horizontal_map_jetLaurentSeries_iff
    (A : Matrix ι ι (jetTower (0 : K) b).lim) (B : Matrix κ κ (jetTower (0 : K) b).lim)
    (G : Matrix ι κ (jetTower (0 : K) c).lim) :
    A.map (jetLaurentSeries 0 b) * G.map (jetLaurentSeries 0 c) =
      (G.map (jetLaurentSeries 0 c)).map (LaurentSeries.rescale q) *
        B.map (jetLaurentSeries 0 b) ↔
      ∀ (n : ℕ) S T H, RepresentsJet n S A → RepresentsJet n T B → RepresentsJet n H G →
        ∀ i j, (S.map Subtype.val * H.map Subtype.val -
          (H.map Subtype.val).map (rescale q) * T.map Subtype.val) i j ∈
            orderGE (0 : K) (b + c + n) := by
  have he : (G.map (jetLaurentSeries (0 : K) c)).map (LaurentSeries.rescale q) =
      (G.map (rescaleJets q c)).map (jetLaurentSeries 0 c) :=
    Matrix.ext fun i j ↦ (jetLaurentSeries_rescaleJets q c (G i j)).symm
  rw [he]
  rw [eq_iff_forall_residual_mem_orderGE (b + c) _ _
    (fun n (p : Matrix ι ι (orderGE (0 : K) b) × Matrix κ κ (orderGE (0 : K) b) ×
        Matrix ι κ (orderGE (0 : K) c)) ↦
      RepresentsJet n p.1 A ∧ RepresentsJet n p.2.1 B ∧ RepresentsJet n p.2.2 G)
    (fun p ↦ p.1.map Subtype.val * p.2.2.map Subtype.val -
      (p.2.2.map Subtype.val).map (rescale q) * p.2.1.map Subtype.val)
    (by
      intro n
      obtain ⟨S, hs⟩ := exists_representsJet n A
      obtain ⟨T, ht⟩ := exists_representsJet n B
      obtain ⟨H, hh⟩ := exists_representsJet n G
      exact ⟨(S, T, H), hs, ht, hh⟩)
    (by
      rintro n ⟨S, T, H⟩ ⟨hs, ht, hh⟩ i j k hk
      have hr : (H.map (rescaleOrderGE q c)).map Subtype.val =
          (H.map Subtype.val).map (rescale q) :=
        Matrix.ext fun i j ↦ rescaleOrderGE_apply q c (H i j)
      rw [coeff_jetLaurentSeries_matrix_mul_of_rep hs hh hk,
        coeff_jetLaurentSeries_matrix_mul_of_rep (hh.rescale q) ht (by omega : k < c + b + n),
        hr, Matrix.sub_apply, map_sub, coeff_sub, sub_eq_zero])]
  simp only [Prod.forall, and_imp]

end TauCeti.meromorphicGerms
