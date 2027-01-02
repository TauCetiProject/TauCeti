/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import TauCeti.Algebra.Lie.UniversalEnveloping.ArtinRees
public import TauCeti.Algebra.Lie.LowerCentralSeries
import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Noetherian.Basic

/-!
# The Artin–Rees lemma for Lie modules

Let `L` be a Lie algebra, finite over a Noetherian commutative ring `R`, and let `I` be an ideal of
`L` which is nilpotent as a Lie algebra. Let `M` be a finitely generated `L`-module, with the
filtration `M ⊇ I M ⊇ I² M ⊇ …` (`LieIdeal.lcs`). For a submodule `N` of `M` there is `k` with
`Iⁿ⁺ᵏ M ∩ N ⊆ Iⁿ N` for all `n`. So the filtration of `M` induces on `N` the same topology as the
filtration of `N` itself. It follows that `I` maps the intersection `⋂ Iⁿ M` onto itself.

The second part is about a subalgebra `H` of `L` whose adjoint action on `L` is nilpotent, for
example the nilradical `𝔫` of a parabolic subalgebra of a reductive Lie algebra. For an `L`-module
`V` the single terms `Hⁿ V` are only `H`-submodules, but their intersection is an `L`-submodule,
`LieSubalgebra.iInfLowerCentralSeries`. If `H` is finite over the Noetherian ring `R` and `V` is
finitely generated over `H`, then by the Artin–Rees lemma the intersection is zero exactly when
every nonzero `L`-submodule `W` of `V` has nonzero coinvariants `W ⧸ H W`. This is how an
`L`-module is separated by its Jacquet quotients `V ⧸ 𝔫ⁿ V`. It is not enough that `V` itself has
nonzero coinvariants, unless `V` is irreducible.

## Main results

* `LieIdeal.exists_lcs_inf_eq`, `LieIdeal.exists_lcs_inf_le`: the Artin–Rees lemma for Lie modules.
* `LieIdeal.lie_iInf_lcs`: `I (⋂ Iⁿ M) = ⋂ Iⁿ M`.
* `LieSubalgebra.iInf_lowerCentralSeries_eq_bot_iff_forall_lowerCentralSeries_one_ne_top`:
  the criterion for `⋂ Hⁿ V = 0`.
* `LieSubalgebra.iInf_lowerCentralSeries_eq_bot_of_isIrreducible`: the case of an irreducible `V`.

## References

* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Wiley (1987), §4.2.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), Chapter 4.
-/

public section

open LieModule TauCeti.UniversalEnvelopingAlgebra

/-! ### The Artin–Rees lemma -/

namespace LieIdeal

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M] (I : LieIdeal R L)

section Noetherian

attribute [local instance] asModule isScalarTower_asModule

variable [IsNoetherianRing R] [Module.Finite R L] [LieRing.IsNilpotent I]
  (hM : ∃ s : Finset M, LieSubmodule.lieSpan R L (s : Set M) = ⊤)

include hM

/-- **The Artin–Rees lemma for Lie modules.** Let `L` be finite over a Noetherian ring `R`, let `I`
be a nilpotent ideal of `L`, and `N` a submodule of a finitely generated `L`-module `M`. Then there
is `k` with `Iⁿ M ∩ N = Iⁿ⁻ᵏ (Iᵏ M ∩ N)` for all `n ≥ k`. -/
theorem exists_lcs_inf_eq (N : LieSubmodule R L M) :
    ∃ k : ℕ, ∀ n ≥ k, I.lcs M n ⊓ N = (fun P ↦ ⁅I, P⁆)^[n - k] (I.lcs M k ⊓ N) := by
  have := finite_of_exists_finset_lieSpan_eq_top (asModule_ι_smul R L M) hM
  let e := lieSubmoduleOrderIso (asModule_ι_smul R L M)
  obtain ⟨k, hk⟩ := I.exists_envelopingIdeal_pow_smul_top_inf_eq (e N)
  refine ⟨k, fun n hn ↦ e.injective ?_⟩
  rw [I.lieSubmoduleOrderIso_iterate_lie_eq_envelopingIdeal_pow_smul, OrderIso.map_inf,
    OrderIso.map_inf, I.lieSubmoduleOrderIso_lcs_eq_envelopingIdeal_pow_smul_top,
    I.lieSubmoduleOrderIso_lcs_eq_envelopingIdeal_pow_smul_top, hk n hn]

/-- **The filtration induced on a submodule.** Let `L` be finite over a Noetherian ring `R`, let `I`
be a nilpotent ideal of `L`, and `N` a submodule of a finitely generated `L`-module `M`. Then there
is `k` with `Iⁿ⁺ᵏ M ∩ N ⊆ Iⁿ N` for all `n`. -/
theorem exists_lcs_inf_le (N : LieSubmodule R L M) :
    ∃ k : ℕ, ∀ n, I.lcs M (n + k) ⊓ N ≤ (I.lcs N n).map N.incl := by
  obtain ⟨k, hk⟩ := I.exists_lcs_inf_eq hM N
  refine ⟨k, fun n ↦ ?_⟩
  rw [hk (n + k) (Nat.le_add_left k n), Nat.add_sub_cancel, map_incl_lcs]
  exact Monotone.iterate (fun _ _ h ↦ LieSubmodule.mono_lie_right I h) n inf_le_right

/-- **Krull's intersection theorem for Lie modules.** Let `L` be finite over a Noetherian ring `R`.
Then a nilpotent ideal `I` of `L` maps the intersection of the submodules `Iⁿ M` of a finitely
generated `L`-module `M` onto itself. -/
theorem lie_iInf_lcs : ⁅I, ⨅ n, I.lcs M n⁆ = ⨅ n, I.lcs M n := by
  have := finite_of_exists_finset_lieSpan_eq_top (asModule_ι_smul R L M) hM
  refine (lieSubmoduleOrderIso (asModule_ι_smul R L M)).injective ?_
  rw [I.lieSubmoduleOrderIso_lie_eq_envelopingIdeal_smul, OrderIso.map_iInf,
    iInf_congr (I.lieSubmoduleOrderIso_lcs_eq_envelopingIdeal_pow_smul_top (asModule_ι_smul R L M))]
  exact I.isArtinRees_envelopingIdeal.smul_iInf_pow_smul_top M

end Noetherian

end LieIdeal

/-! ### Subalgebras with nilpotent adjoint action -/

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (H : LieSubalgebra R L)
  (V : Type*) [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

variable [IsNilpotent H L]

variable {V} in
/-- **Separation by the coinvariants of submodules.** Let `H` be a subalgebra of `L`, finite over a
Noetherian ring `R`, whose adjoint action on `L` is nilpotent, and let `V` be an `L`-module which is
finitely generated over `H`. The intersection of the submodules `Hⁿ V` is zero exactly when
`H W ≠ W` for every nonzero `L`-submodule `W` of `V`. -/
theorem iInf_lowerCentralSeries_eq_bot_iff_forall_lowerCentralSeries_one_ne_top
    [IsNoetherianRing R] [Module.Finite R H]
    (hV : ∃ s : Finset V, LieSubmodule.lieSpan R H (s : Set V) = ⊤) :
    ⨅ n, lowerCentralSeries R H V n = ⊥ ↔
      ∀ W : LieSubmodule R L V, W ≠ ⊥ → lowerCentralSeries R H W 1 ≠ ⊤ := by
  refine ⟨fun h W hW h₁ ↦ hW ?_, fun h ↦ ?_⟩
  · have hn (n : ℕ) : lowerCentralSeries R H W n = ⊤ := by
      induction n with
      | zero => exact lowerCentralSeries_zero R H W
      | succ n ih => rwa [lowerCentralSeries_succ, ih]
    refine (LieSubmodule.eq_bot_iff _).2 fun w hw ↦ ?_
    rw [← LieSubmodule.mem_bot (R := R) (L := H), ← h, LieSubmodule.mem_iInf]
    intro n
    exact map_lowerCentralSeries_le n (W.incl.restrictLie H)
      (LieSubmodule.mem_map_of_mem (m := ⟨w, hw⟩) (hn n ▸ LieSubmodule.mem_top _))
  · by_contra hne
    have : LieRing.IsNilpotent H :=
      Function.Injective.lieModuleIsNilpotent (f := (LieHom.id : H →ₗ⁅R⁆ H))
        (g := H.toSubmodule.subtype) (fun x y ↦ (H.coe_bracket x y).symm) Subtype.val_injective
    have : LieModule.IsNilpotent H (⊤ : LieIdeal R H) := isNilpotent_of_top_iff'.2 this
    have hK := (⊤ : LieIdeal R H).lie_iInf_lcs hV
    simp only [LieIdeal.lcs_top] at hK
    let W := H.iInfLowerCentralSeries V
    let f := W.incl.restrictLie H
    have hf : (⊤ : LieSubmodule R H W).map f = ⨅ n, lowerCentralSeries R H V n := by
      ext v
      simp [f, W]
    refine h W ((H.iInfLowerCentralSeries_eq_bot_iff V).not.2 hne) ?_
    refine LieSubmodule.map_injective_of_injective (f := f) Subtype.val_injective ?_
    rw [lowerCentralSeries_succ, lowerCentralSeries_zero, LieSubmodule.map_bracket_eq, hf, hK]

/-- Let `H` be a subalgebra of `L` whose adjoint action on `L` is nilpotent. If an irreducible
`L`-module `V` has nonzero coinvariants `V ⧸ H V`, then the intersection of the submodules `Hⁿ V` is
zero. -/
theorem iInf_lowerCentralSeries_eq_bot_of_isIrreducible [IsIrreducible R L V]
    (h : lowerCentralSeries R H V 1 ≠ ⊤) : ⨅ n, lowerCentralSeries R H V n = ⊥ := by
  by_contra hne
  have hW : H.iInfLowerCentralSeries V = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left
      ((H.iInfLowerCentralSeries_eq_bot_iff V).not.2 hne)
  exact h (eq_top_iff.2 fun v _ ↦
    (H.mem_iInfLowerCentralSeries V).1 (hW ▸ LieSubmodule.mem_top v) 1)

end LieSubalgebra
