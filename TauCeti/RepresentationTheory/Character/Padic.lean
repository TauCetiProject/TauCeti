/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Translation
public import TauCeti.NumberTheory.Padics.Translation

/-!
# Detecting distinct p-adic characters on a coset of bounded index

Normalize the difference of the two characters by a value of maximal norm. The
stabilizer of the reduction then gives a right coset on which they always differ.
The bound on its index is uniform in the two representations. This variant of the
mod-p image bound of Faltings and Deligne uses translates of the character
difference and requires no choice of invariant lattice.

## References

* G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*,
  Invent. Math. 73 (1983), 349–366, proof of Satz 5.
* P. Deligne, *Preuve des conjectures de Tate et de Shafarevitch*,
  Séminaire Bourbaki 1983/84, exposé 616, Théorème 3.1 and proof, p. 40.
-/

public section

open Module TauCeti

namespace Representation

variable {p : ℕ} [Fact p.Prime] {G V W : Type*} [Group G]
  [TopologicalSpace G] [CompactSpace G] [ContinuousMul G]
  [AddCommGroup V] [Module ℚ_[p] V]
  [AddCommGroup W] [Module ℚ_[p] W]
  {ρ : Representation ℚ_[p] G V} {σ : Representation ℚ_[p] G W}

/-- A nonzero difference of continuous characters is nonzero on an entire
right coset. The index bound uses the dimensions of the two endomorphism spaces.
No invariant lattice or semisimplicity is required. -/
theorem exists_isOpen_character_ne_on_coset
    (hc : Continuous ρ.character) (hc' : Continuous σ.character)
    (hne : ρ.character ≠ σ.character) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧
      H.index ≤ p ^ (finrank ℚ_[p] V ^ 2 + finrank ℚ_[p] W ^ 2) ∧
      ρ.ker ⊓ σ.ker ≤ H ∧
      ∃ g : G, ∀ b : G, b * g⁻¹ ∈ H → ρ.character b ≠ σ.character b := by
  let δ := ρ.character - σ.character
  have hd : Continuous δ := hc.sub hc'
  obtain ⟨g, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hd.norm.continuousOn
  have hle (x : G) : ‖δ x‖ ≤ ‖δ g‖ := hmax (Set.mem_univ x)
  have hn : δ g ≠ 0 := by
    intro he
    apply hne
    ext x
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hle x).trans_eq (by rw [he, norm_zero])))
  let f (x : G) := δ x / δ g
  have hf (x : G) : ‖f x‖ ≤ 1 := by
    unfold f
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hn)).mpr (hle x)
  obtain ⟨U, hU, hdim, hw⟩ := ρ.exists_submodule_translate_sub_character_div σ (δ g)
  refine ⟨residualStabilizer f, isOpen_residualStabilizer f (hd.div_const _), ?_, ?_, g, ?_⟩
  · exact (index_residualStabilizer_le f hf hw).trans
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hdim)
  · intro a ha
    rw [mem_residualStabilizer]
    have hr : ρ a = 1 := MonoidHom.mem_ker.mp ha.1
    have hs : σ a = 1 := MonoidHom.mem_ker.mp ha.2
    simp [f, δ, character, hr, hs]
  · intro b hb he
    have h := (mem_residualStabilizer f _).mp hb g
    have hb' : δ b = 0 := sub_eq_zero.mpr he
    simp [f, hb', hn] at h

end Representation
