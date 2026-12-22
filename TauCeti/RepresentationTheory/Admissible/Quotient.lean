/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Admissible
public import TauCeti.RepresentationTheory.GFinite
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Quotients of representations with finite multiplicities

Let `ρ` be a representation of a monoid `G` over a field with finite multiplicities
(`Representation.HasFiniteMultiplicities`): `Hom_G(σ, ρ)` is finite-dimensional for every
irreducible `σ`. This file shows that `Hom_G(σ, ρ)` is then finite-dimensional for every
finite-dimensional `σ`, irreducible or not, by induction on `dim σ` along an irreducible
subrepresentation of `σ`. It also shows that quotients of `ρ` have finite multiplicities when `ρ`
is semisimple, a quotient of a semisimple representation being isomorphic to a subrepresentation.

Semisimplicity is what the quotient statement needs: maps from an irreducible `σ` to a quotient of
`ρ` need not lift to `ρ`. The actions of `K` on the `(𝔤, K)`-modules of harmonic analysis are
semisimple, since `K` is compact
(`TauCeti/RepresentationTheory/GKModule/Compatible/Semisimple.lean`).

## Main statements

* `Representation.HasFiniteMultiplicities.finiteDimensional_of_finiteDimensional`: into a
  representation with finite multiplicities, the intertwining maps from a finite-dimensional
  representation form a finite-dimensional space.
* `Representation.HasFiniteMultiplicities.of_surjective`,
  `Representation.HasFiniteMultiplicities.quotient`: a quotient of a semisimple representation with
  finite multiplicities has finite multiplicities.
* `Representation.exists_finiteDimensional_subrepresentation_of_finset`: finitely many `G`-finite
  vectors lie in a common finite-dimensional subrepresentation.
-/

public section

namespace Representation

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- Finitely many `G`-finite vectors lie in a common finite-dimensional subrepresentation. -/
theorem exists_finiteDimensional_subrepresentation_of_finset (s : Finset V)
    (hs : ∀ v ∈ s, ρ.IsGFinite v) :
    ∃ W : Subrepresentation ρ, FiniteDimensional k W.toSubmodule ∧ ∀ v ∈ s, v ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥, ?_, by simp⟩
    rw [Subrepresentation.toSubmodule_bot]
    infer_instance
  | insert v s _ ih =>
    obtain ⟨W, hW, hsW⟩ := ih fun w hw ↦ hs w (Finset.mem_insert_of_mem hw)
    obtain ⟨W', hW', hvW'⟩ := (ρ.isGFinite_iff_exists_subrepresentation v).1
      (hs v (Finset.mem_insert_self v s))
    refine ⟨W' ⊔ W, ?_, fun w hw ↦ ?_⟩
    · rw [Subrepresentation.toSubmodule_sup]
      infer_instance
    · obtain rfl | hw := Finset.mem_insert.1 hw
      · exact (le_sup_left : W' ≤ W' ⊔ W) hvW'
      · exact (le_sup_right : W ≤ W' ⊔ W) (hsW w hw)

namespace HasFiniteMultiplicities

/-- **Intertwining maps from a finite-dimensional representation.** If `ρ` has finite
multiplicities, then `Hom_G(σ, ρ)` is finite-dimensional for every finite-dimensional `σ`; no
semisimplicity of `σ` is assumed. -/
theorem finiteDimensional_of_finiteDimensional (hρ : ρ.HasFiniteMultiplicities)
    [FiniteDimensional k W] (σ : Representation k G W) :
    FiniteDimensional k (IntertwiningMap σ ρ) := by
  induction h : Module.finrank k W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
  subst h
  obtain hW | hW := subsingleton_or_nontrivial W
  · have : Subsingleton (IntertwiningMap σ ρ) :=
      ⟨fun f f' ↦ IntertwiningMap.ext (LinearMap.ext fun w ↦ by simp [Subsingleton.elim w 0])⟩
    infer_instance
  -- Restrict to an irreducible subrepresentation `U`; the kernel of the restriction is embedded
  -- in the space of maps from the quotient `σ / U`.
  obtain ⟨U, hU0, hU⟩ := σ.exists_isIrreducible_subrepresentation
  have := hρ.finiteDimensional U.toRepresentation
  have hU' : U.toSubmodule ≠ ⊥ := fun h ↦
    hU0 (Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_bot.symm))
  have hlt : Module.finrank k (W ⧸ U.toSubmodule) < Module.finrank k W := by
    have := Submodule.finrank_quotient_add_finrank U.toSubmodule
    have := Submodule.one_le_finrank_iff.2 hU'
    lia
  have := ih _ hlt U.quotient rfl
  let r : IntertwiningMap σ ρ →ₗ[k] IntertwiningMap U.toRepresentation ρ :=
    (IntertwiningMap.llcomp U.toRepresentation σ ρ).flip U.subtype
  let q : IntertwiningMap U.quotient ρ →ₗ[k] IntertwiningMap σ ρ :=
    (IntertwiningMap.llcomp σ U.quotient ρ).flip U.mkQ
  have hker : r.ker ≤ q.range := by
    intro f hf
    have hf' : U.toSubmodule ≤ f.toLinearMap.ker := fun w hw ↦ by
      simpa [r, ← IntertwiningMap.comp_def] using
        congr(($(LinearMap.mem_ker.1 hf) : IntertwiningMap _ _) ⟨w, hw⟩)
    refine ⟨⟨U.toSubmodule.liftQ f.toLinearMap hf', fun g ↦ ?_⟩, ?_⟩
    · ext w
      exact IntertwiningMap.isIntertwining σ ρ f g w
    · ext w
      simp [q, ← IntertwiningMap.comp_def]
  have : FiniteDimensional k r.ker := Submodule.finiteDimensional_of_le hker
  have : FiniteDimensional k (IntertwiningMap σ ρ ⧸ r.ker) :=
    r.quotKerEquivRange.symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient r.ker

/-- **Quotients of a semisimple representation with finite multiplicities.** The target of a
surjective intertwining map from a semisimple representation with finite multiplicities has finite
multiplicities, being isomorphic to a complement of the kernel. -/
theorem of_surjective [ρ.IsSemisimpleRepresentation] (hρ : ρ.HasFiniteMultiplicities)
    (f : IntertwiningMap ρ σ) (hf : Function.Surjective f) : σ.HasFiniteMultiplicities := by
  obtain ⟨C, hC⟩ := exists_isCompl f.ker
  have hker : f.ker = f.ker.mkQ.ker := Subrepresentation.toSubmodule_injective <|
    f.ker.toSubmodule.ker_mkQ.symm.trans (congrArg LinearMap.ker f.ker.toLinearMap_mkQ).symm
  let e := (IntertwiningMap.equivOfSurjectiveOfKerEq f f.ker.mkQ hf f.ker.mkQ_surjective hker).trans
    (Subrepresentation.quotientEquivOfIsCompl hC)
  exact (hρ.subrepresentation C).of_injective e.toIntertwiningMap e.injective

/-- The quotient of a semisimple representation with finite multiplicities by a subrepresentation
has finite multiplicities. -/
theorem quotient [ρ.IsSemisimpleRepresentation] (hρ : ρ.HasFiniteMultiplicities)
    (N : Subrepresentation ρ) : N.quotient.HasFiniteMultiplicities :=
  hρ.of_surjective N.mkQ N.mkQ_surjective

end HasFiniteMultiplicities

end Representation
