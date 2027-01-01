/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Polynomial.Evaluation
public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Regularity
public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Gauge.Basic
import TauCeti.Analysis.MvPolynomial.ContDiff

/-!
# Regular coordinates from polynomial equations

For a polynomial system, only the undifferentiated lower terms need to
be checked for first-order dependence. The compatible inverse at every
stage then follows for the actual iterated total derivatives, including
the derivatives of the coefficients. Smooth families of base points and
background jets are allowed on the regular locus.
-/

public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

namespace PolynomialModel

open MvPolynomial PolynomialJet

variable {σ α β γ R : Type*} {m : ℕ} {p : σ}

/-- Substitution of the base point and the background commutes with formation
of both gauge and scalar principal coefficients. -/
theorem symbolAt_gaugeSymbol {τ : Type*} [CommRing R] [DecidableEq α]
    (x : Option σ → R) (b : γ → Multi (Option σ) (m + 1) → R)
    (g : Matrix (Unit ⊕ σ) (Unit ⊕ σ) (Coeff σ γ R)) (H : Matrix τ τ (Coeff σ γ R)) :
    let f := aeval (R := R) (Sum.elim x fun c ↦ b c ⟨0, by simp⟩)
    symbolAt x b (gaugeSymbol g H α) = gaugeSymbol (g.map f) (H.map f) α := by
  funext i j k l
  rcases i with a | (⟨a, i⟩ | a) <;> rcases j with c | (⟨c, j⟩ | c) <;>
    simp only [symbolAt_apply, gaugeSymbol] <;> try split_ifs
  all_goals simp [gaugeCoeff_apply]

/-- Arbitrary values can be prescribed simultaneously for all free entries
and all selected total derivatives. -/
theorem existsUnique_prolonged [CommRing R] [Fintype σ] [Fintype α] [Fintype β]
    (x : Option σ → R) (b : γ → Multi (Option σ) (m + 1) → R)
    (K : Symbol σ α β (Coeff σ γ R)) (L : α ⊕ β → Jet σ α β γ R)
    (hL : ∀ i, L i ∈ stage R (Option σ) ((α ⊕ β) ⊕ γ) 1)
    (D : Blocks p (symbolAt x b K)) (y : Free p α β m → R) (v : Row σ α β m → R) :
    ∃! u : Slot σ α β (m + 2) → R, (∀ t : Free p α β m, u t.val = y t) ∧
      prolonged x b u K L = v := by
  simp only [prolonged_eq]
  exact D.existsUnique_of_free (isLowerOrder_lower x b K L hL) y v

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {s : Set E} {n : WithTop ℕ∞}
  {x : E → Option σ → 𝕜} {b : E → γ → Multi (Option σ) (m + 1) → 𝕜}
  (hx : ∀ k, ContDiffOn 𝕜 n (fun z ↦ x z k) s)
  (hb : ∀ c I, ContDiffOn 𝕜 n (fun z ↦ b z c I) s)

include hx

/-- The symbol needs only smooth base coordinates and background values of order zero. -/
theorem contDiffOn_symbolAt (hb₀ : ∀ c, ContDiffOn 𝕜 n (fun z ↦ b z c ⟨0, by simp⟩) s)
    (K : Symbol σ α β (Coeff σ γ 𝕜)) (i j : α ⊕ β) (k l : Option σ) :
    ContDiffOn 𝕜 n (fun z ↦ symbolAt (x z) (b z) K i j k l) s := by
  simp only [symbolAt_apply]
  refine ContDiffOn.aeval_mvPolynomial ?_ _
  rintro (r | c)
  · exact hx r
  exact hb₀ c

include hb

/-- The finite jet assignment, extended by zero, varies smoothly in each variable. -/
theorem contDiffOn_values {u : E → Slot σ α β (m + 2) → 𝕜}
    (hu : ∀ i, ContDiffOn 𝕜 n (fun z ↦ u z i) s) (v : Index σ α β γ) :
    ContDiffOn 𝕜 n (fun z ↦ values (x z) (b z) (u z) v) s := by
  rcases v with k | ⟨j | c, I⟩
  · exact hx k
  · by_cases h : I.degree ≤ m + 2
    · simp only [values, dite_eq_left h]
      exact hu _
    simp only [values, dite_eq_right h]
    exact contDiffOn_const
  by_cases h : I.degree ≤ m + 1
  · simp only [values, dite_eq_left h]
    exact hb _ _
  simp only [values, dite_eq_right h]
  exact contDiffOn_const

variable [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype β]
  (K : Symbol σ α β (Coeff σ γ 𝕜)) (L : α ⊕ β → Jet σ α β γ 𝕜)

/-- The evaluated lower-order polynomial preserves smooth families of jets. -/
theorem contDiffOn_lower {u : E → Slot σ α β (m + 2) → 𝕜} (hu : ContDiffOn 𝕜 n u s) :
    ContDiffOn 𝕜 n (fun z ↦ lower (x z) (b z) K L (u z)) s := by
  rw [contDiffOn_pi]
  intro i
  simp only [lower_apply]
  exact ContDiffOn.aeval_mvPolynomial (contDiffOn_values hx hb (contDiffOn_pi.mp hu)) _

/-- Smoothness equivalence for the original polynomial system. Coefficients may
vary with the background and the point. -/
theorem contDiffOn_iff_prolonged
    (hL : ∀ i, L i ∈ stage 𝕜 (Option σ) ((α ⊕ β) ⊕ γ) 1)
    (hd : ∀ z ∈ s, Nonempty (Blocks p (symbolAt (x z) (b z) K)))
    (u : E → Slot σ α β (m + 2) → 𝕜) :
    ContDiffOn 𝕜 n u s ↔
      (∀ t : Free p α β m, ContDiffOn 𝕜 n (fun z ↦ u z t.val) s) ∧
      ContDiffOn 𝕜 n (fun z ↦ prolonged (x z) (b z) (u z) K L) s := by
  simp only [prolonged_eq]
  exact contDiffOn_iff_free_equations (K := fun z ↦ symbolAt (x z) (b z) K)
    (R := fun z ↦ lower (x z) (b z) K L) (contDiffOn_symbolAt hx (fun c ↦ hb c _) K)
    (fun _ hu ↦ contDiffOn_lower hx hb K L hu) hd
    (fun z _ ↦ isLowerOrder_lower (x z) (b z) K L hL) u

end PolynomialModel

end TauCeti.YangMillsJet.Prolongation
