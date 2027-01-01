/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Admissible
public import TauCeti.RepresentationTheory.GFinite
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Comap
import TauCeti.RepresentationTheory.Subrepresentation.Quotient
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Quotients of representations with finite multiplicities

Let `ρ` be a representation of a monoid `G` over a field with finite multiplicities
(`Representation.HasFiniteMultiplicities`): `Hom_G(σ, ρ)` is finite-dimensional for every
irreducible `σ`. This file shows that `Hom_G(σ, ρ)` is then finite-dimensional for every
finite-dimensional `σ`, irreducible or not, by induction on `dim σ` along an irreducible
subrepresentation of `σ`. Consequently, if `σ'` is a second action commuting with `ρ`, then a
`G`-finite vector whose `σ'`-orbit stays in a subrepresentation of `ρ` with finite multiplicities is
finite for `σ'`. The file also shows that quotients of `ρ` have finite multiplicities when `ρ`
is semisimple, a quotient of a semisimple representation being isomorphic to a subrepresentation.
The same splitting lifts maps into a quotient of a semisimple representation.

Semisimplicity is what the quotient statement needs: maps from an irreducible `σ` to a quotient of
`ρ` need not lift to `ρ`. The actions of `K` on the `(𝔤, K)`-modules of harmonic analysis are
semisimple, since `K` is compact
(`TauCeti/RepresentationTheory/GKModule/Compatible/Semisimple.lean`).

## Main statements

* `Representation.HasFiniteMultiplicities.finiteDimensional_of_finiteDimensional`: into a
  representation with finite multiplicities, the intertwining maps from a finite-dimensional
  representation form a finite-dimensional space.
* `Representation.HasFiniteMultiplicities.isGFinite_of_commute`: finiteness of the orbits of a
  commuting action.
* `Representation.HasFiniteMultiplicities.of_surjective`,
  `Representation.HasFiniteMultiplicities.quotient`: a quotient of a semisimple representation with
  finite multiplicities has finite multiplicities.
* `Representation.HasFiniteMultiplicities.finiteDimensional_intertwiningMap_right`: from such a
  representation, the intertwining maps to an irreducible one form a finite-dimensional space.
* `Representation.IntertwiningMap.exists_sub_apply_mem`: lifting an intertwining map through one
  with semisimple source, modulo a subrepresentation of the target.
-/

public section

namespace Representation

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- **Lifting modulo a subrepresentation.** Let `ρ` be semisimple and let `f : ρ → σ` and
`g : τ → σ` be intertwining maps. If the image of `g` lies in the sum of the image of `f` and a
subrepresentation `N` of `σ`, then `g` lifts through `f` modulo `N`. -/
theorem IntertwiningMap.exists_sub_apply_mem {X : Type*} [AddCommGroup X] [Module k X]
    {τ : Representation k G X} [ρ.IsSemisimpleRepresentation] (f : ρ.IntertwiningMap σ)
    (N : Subrepresentation σ) (g : τ.IntertwiningMap σ) (h : ∀ x, g x ∈ f.range ⊔ N) :
    ∃ F : τ.IntertwiningMap ρ, ∀ x, g x - f (F x) ∈ N := by
  have hN (v w : W) : N.mkQ v = N.mkQ w ↔ v - w ∈ N := by
    rw [Subrepresentation.coe_mkQ, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      Subrepresentation.mem_toSubmodule]
  -- The composite `f'` of `f` with the quotient map has a section `s` over its range.
  let f' := N.mkQ.comp f
  obtain ⟨s, hs⟩ := (f'.codRestrict f'.range fun v ↦ ⟨v, rfl⟩).exists_comp_eq_id_of_surjective
    fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext ((f'.codRestrict_apply_coe _ _ v).trans hv)⟩
  have hf' (v) : f' v = N.mkQ (f v) := comp_apply ..
  have hs' (y) : f' (s y) = y := by
    have h := congrArg Subtype.val (DFunLike.congr_fun hs y)
    rw [comp_apply, id_apply] at h
    exact (f'.codRestrict_apply_coe _ _ _).symm.trans h
  let g' := (N.mkQ.comp g).codRestrict f'.range fun x ↦ by
    have hx := h x
    rw [← Subrepresentation.mem_toSubmodule, Subrepresentation.toSubmodule_sup,
      IntertwiningMap.range_toSubmodule] at hx
    obtain ⟨_, ⟨v, rfl⟩, n, hn, hx⟩ := Submodule.mem_sup.1 hx
    exact ⟨v, ((hN _ _).2 (by simpa [← hx] using hn)).symm⟩
  have hg' (x) : (g' x : W ⧸ N.toSubmodule) = N.mkQ (g x) :=
    ((N.mkQ.comp g).codRestrict_apply_coe _ _ x).trans (comp_apply ..)
  exact ⟨s.comp g', fun x ↦ (hN _ _).1 <| by rw [← hg', comp_apply, ← hf', hs']⟩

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
    have h0 : f.comp U.subtype = 0 := by
      rw [IntertwiningMap.comp_def, ← LinearMap.flip_apply]
      exact LinearMap.mem_ker.1 hf
    have hf' : U.toSubmodule ≤ f.toLinearMap.ker := fun w hw ↦ by
      have := congr($h0 ⟨w, hw⟩)
      rwa [IntertwiningMap.comp_apply, IntertwiningMap.coe_zero, Pi.zero_apply,
        Subrepresentation.coe_subtype] at this
    exact ⟨U.liftQ f hf', by simp [q, ← IntertwiningMap.comp_def]⟩
  have : FiniteDimensional k r.ker := Submodule.finiteDimensional_of_le hker
  have : FiniteDimensional k (IntertwiningMap σ ρ ⧸ r.ker) :=
    r.quotKerEquivRange.symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient r.ker

/-- **Finite orbits of a commuting action.** Let `σ` be an action on `V` commuting with `ρ`, and let
`v` be a `G`-finite vector for `ρ`. If the `σ`-orbit of `v` lies in a subrepresentation `P` of `ρ`
with finite multiplicities, then it spans a finite-dimensional space. -/
theorem isGFinite_of_commute {H : Type*} [Monoid H] {σ : Representation k H V}
    {P : Subrepresentation ρ} (hP : HasFiniteMultiplicities P.toRepresentation)
    (hc : ∀ g h, Commute (ρ g) (σ h)) {v : V} (hv : ρ.IsGFinite v) (h : ∀ a, σ a v ∈ P) :
    σ.IsGFinite v := by
  let W := ρ.cyclicSubrepresentation v
  have : FiniteDimensional k W.toSubmodule := by
    rw [toSubmodule_cyclicSubrepresentation]
    exact (ρ.isGFinite_iff v).1 hv
  have := hP.finiteDimensional_of_finiteDimensional W.toRepresentation
  -- `σ a` restricts to an intertwining map from the span `W` of the `ρ`-orbit of `v` to `P`.
  let s (a : H) : IntertwiningMap ρ ρ := ⟨σ a, fun g ↦ (hc g a).symm⟩
  have hs (a : H) (w : V) : s a w = σ a w := congrFun (IntertwiningMap.coe_mk ..) w
  have hW (a : H) (w : W.toSubmodule) : (s a).comp W.subtype w ∈ P.toSubmodule := by
    simpa using Subrepresentation.mem_comap.1 <| cyclicSubrepresentation_le_iff.2
      (Subrepresentation.mem_comap.2 (h a) : v ∈ P.comap (s a)) w.property
  let T (a : H) : IntertwiningMap W.toRepresentation P.toRepresentation :=
    ((s a).comp W.subtype).codRestrict P (hW a)
  -- The orbit of `v` is the image of the maps `T a` under evaluation at `v`.
  refine IsGFinite.of_apply_eq (M := IntertwiningMap W.toRepresentation P.toRepresentation) (u := T)
    (P.toSubmodule.subtype ∘ₗ
      LinearMap.applyₗ (⟨v, mem_cyclicSubrepresentation_self v⟩ : W.toSubmodule) ∘ₗ
        IntertwiningMap.toLinearMapl W.toRepresentation P.toRepresentation) fun a ↦ ?_
  simp [T, hs]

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

/-- **Intertwining maps to an irreducible representation.** If `ρ` is semisimple with finite
multiplicities, then `Hom_G(ρ, σ)` is finite-dimensional for every irreducible `σ`. -/
theorem finiteDimensional_intertwiningMap_right [ρ.IsSemisimpleRepresentation]
    (hρ : ρ.HasFiniteMultiplicities) (σ : Representation k G W) [σ.IsIrreducible] :
    FiniteDimensional k (IntertwiningMap ρ σ) := by
  have hsurj (φ : IntertwiningMap ρ σ) (hφ : φ ≠ 0) : Function.Surjective φ :=
    (IsIrreducible.surjective_or_eq_zero φ).resolve_right hφ
  obtain h | ⟨φ, hφ⟩ := forall_or_exists_not fun φ : IntertwiningMap ρ σ ↦ φ = 0
  · have : Subsingleton (IntertwiningMap ρ σ) := ⟨fun φ φ' ↦ (h φ).trans (h φ').symm⟩
    infer_instance
  have := hρ.finiteDimensional σ
  -- `σ` is a quotient of `ρ`, so `End_G(σ)` is finite-dimensional.
  have : FiniteDimensional k (IntertwiningMap σ σ) :=
    (hρ.of_surjective φ (hsurj φ hφ)).finiteDimensional σ
  -- An intertwining map `ρ → σ` is determined by its composites with the maps `σ → ρ`.
  refine Module.Finite.of_injective (IntertwiningMap.llcomp σ ρ σ)
    ((injective_iff_map_eq_zero _).2 fun ψ hψ ↦ ?_)
  by_contra h0
  obtain ⟨s, hs⟩ := ψ.exists_comp_eq_id_of_surjective (hsurj ψ h0)
  have hψs : ψ.comp s = 0 := by rw [IntertwiningMap.comp_def, hψ, LinearMap.zero_apply]
  refine h0 (DFunLike.ext _ _ fun v ↦ ?_)
  simpa [hψs] using (DFunLike.congr_fun hs (ψ v)).symm

end HasFiniteMultiplicities

end Representation
