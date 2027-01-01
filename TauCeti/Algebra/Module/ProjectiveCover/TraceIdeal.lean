/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Support
public import TauCeti.Algebra.Module.Trace.TwoSidedIdeal
import TauCeti.Algebra.Module.Trace.Generation
import Mathlib.RingTheory.Finiteness.Small

/-!
# Trace ideals of labelled projective covers

Each set `U` of simple labels gives an idempotent two-sided ideal, the trace ideal of the
covering projectives with labels in `U`. It fixes the simples with labels in `U` and kills the
others, and the modules it kills are those supported outside `U`. Consequently these ideals are
ordered in the same way as the sets of labels.

Every idempotent two-sided ideal that is finitely generated as a left ideal arises in this way:
its labels are those of the simples it does not kill.

## References

* M. Auslander, M. I. Platzeck and G. Todorov, *Homological theory of idempotent ideals*,
  Trans. Amer. Math. Soc. **332** (1992), 667–692, whose introduction records that the idempotent
  ideals of an Artin algebra are the traces of its projective modules.
-/

public section

open CategoryTheory

namespace TauCeti.LabelledCovers

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

/-- The trace ideal of the covering projectives with labels in `U`. -/
noncomputable def traceIdeal (U : Set I) : TwoSidedIdeal R :=
  Module.traceIdeal R fun j : U ↦ D.P j

variable (U V : Set I)

/-- The labelled trace ideal is the trace of the selected covers in the regular module. -/
theorem asIdeal_traceIdeal :
    (D.traceIdeal U).asIdeal = Module.traceFamily R (fun j : U ↦ D.P j) R :=
  Module.asIdeal_traceIdeal R _

/-- The product of the trace ideal with a module is the trace of the selected covers. -/
theorem traceIdeal_smul_top (M : Type*) [AddCommGroup M] [Module R M] :
    (D.traceIdeal U).asIdeal • (⊤ : Submodule R M) =
      Module.traceFamily R (fun j : U ↦ D.P j) M :=
  Module.traceIdeal_smul_top R _ M

/-- Labelled trace ideals are idempotent. -/
theorem traceIdeal_mul_self :
    (D.traceIdeal U).asIdeal * (D.traceIdeal U).asIdeal = (D.traceIdeal U).asIdeal :=
  Module.traceIdeal_mul_self R _

variable {U V}

/-- To bound the product of a trace ideal with a module it suffices to bound the ranges of maps
from the selected covers. -/
theorem traceIdeal_smul_top_le_iff {M : ModuleCat.{v} R} {N : Submodule R M} :
    (D.traceIdeal U).asIdeal • (⊤ : Submodule R M) ≤ N ↔
      ∀ j ∈ U, ∀ f : D.P j ⟶ M, LinearMap.range f.hom ≤ N := by
  rw [traceIdeal_smul_top, Module.traceFamily_le_iff]
  exact ⟨fun h j hj f ↦ h ⟨j, hj⟩ f.hom, fun h j f ↦ h j j.property (ModuleCat.ofHom f)⟩

/-- The range of a map from a selected cover lies in the product with the trace ideal. -/
theorem range_le_traceIdeal_smul_top {M : ModuleCat.{v} R} {j : I} (hj : j ∈ U)
    (f : D.P j ⟶ M) : LinearMap.range f.hom ≤ (D.traceIdeal U).asIdeal • (⊤ : Submodule R M) :=
  (D.traceIdeal_smul_top_le_iff.mp le_rfl) j hj f

/-- The trace ideal kills exactly the modules supported outside the selected labels. -/
theorem traceIdeal_smul_top_eq_bot_iff {M : ModuleCat.{v} R} :
    (D.traceIdeal U).asIdeal • (⊤ : Submodule R M) = ⊥ ↔ D.supportedOn Uᶜ M := by
  rw [← le_bot_iff, traceIdeal_smul_top_le_iff, D.supportedOn_iff]
  simp only [LinearMap.range_le_bot_iff, Set.notMem_compl_iff]
  exact forall₃_congr fun _ _ f ↦
    ⟨fun h ↦ ModuleCat.hom_ext h, fun h ↦ congrArg ModuleCat.Hom.hom h⟩

/-- The trace ideal generates each selected cover. -/
theorem traceIdeal_smul_top_P {j : I} (hj : j ∈ U) :
    (D.traceIdeal U).asIdeal • (⊤ : Submodule R (D.P j)) = ⊤ := by
  simpa [top_le_iff] using D.range_le_traceIdeal_smul_top hj (𝟙 (D.P j))

/-- The trace ideal generates every quotient of a selected cover. -/
theorem traceIdeal_smul_top_of_epi {j : I} (hj : j ∈ U) {M : ModuleCat.{v} R} (p : D.P j ⟶ M)
    [Epi p] : (D.traceIdeal U).asIdeal • (⊤ : Submodule R M) = ⊤ :=
  top_le_iff.mp ((LinearMap.range_eq_top.mpr
    ((ModuleCat.epi_iff_surjective p).mp inferInstance)).ge.trans
      (D.range_le_traceIdeal_smul_top hj p))

/-- The trace ideal does not kill a labelled simple exactly when its label is selected. -/
@[simp]
theorem traceIdeal_smul_top_L_ne_bot_iff {j : I} :
    (D.traceIdeal U).asIdeal • (⊤ : Submodule R (D.L j)) ≠ ⊥ ↔ j ∈ U := by
  rw [ne_eq, traceIdeal_smul_top_eq_bot_iff, supportedOn_simple_iff, Set.notMem_compl_iff]

/-- Labelled trace ideals are ordered like their sets of labels. -/
@[simp]
theorem traceIdeal_le_traceIdeal_iff : D.traceIdeal U ≤ D.traceIdeal V ↔ U ⊆ V := by
  constructor
  · intro h j hj
    rw [← D.traceIdeal_smul_top_L_ne_bot_iff] at hj ⊢
    exact ne_bot_of_le_ne_bot hj
      (Submodule.smul_mono_left (TwoSidedIdeal.asIdeal_le_asIdeal.mpr h))
  · intro h
    rw [← TwoSidedIdeal.asIdeal_le_asIdeal, asIdeal_traceIdeal, asIdeal_traceIdeal]
    exact Module.traceFamily_comp_le R (fun j : V ↦ D.P j) R (Set.inclusion h)

/-- Distinct sets of labels have distinct trace ideals. -/
theorem traceIdeal_injective : Function.Injective D.traceIdeal := fun _ _ h ↦
  Set.Subset.antisymm (D.traceIdeal_le_traceIdeal_iff.mp h.le)
    (D.traceIdeal_le_traceIdeal_iff.mp h.ge)

/-- Strict inclusion of labelled trace ideals is strict inclusion of sets of labels. -/
@[simp]
theorem traceIdeal_lt_traceIdeal_iff : D.traceIdeal U < D.traceIdeal V ↔ U ⊂ V := by
  rw [lt_iff_le_not_ge, traceIdeal_le_traceIdeal_iff, traceIdeal_le_traceIdeal_iff]
  rfl

/-- The empty set of labels gives the zero ideal. -/
@[simp]
theorem traceIdeal_empty : D.traceIdeal ∅ = ⊥ := by
  have h : (D.traceIdeal ∅).asIdeal = ⊥ := by
    rw [asIdeal_traceIdeal, Module.traceFamily_eq_bot_iff]
    exact fun j ↦ j.property.elim
  exact le_bot_iff.mp (TwoSidedIdeal.asIdeal_le_asIdeal.mp (h.trans_le bot_le))

/-- If a left ideal fixes a finitely generated module, then that module is generated by the
covers of the simples which the ideal does not kill. -/
theorem traceIdeal_smul_top_of_smul_top_eq_top {K : Ideal R} {M : ModuleCat.{v} R}
    [Module.Finite R M] (hM : K • (⊤ : Submodule R M) = ⊤) :
    (D.traceIdeal {j | K • (⊤ : Submodule R (D.L j)) ≠ ⊥}).asIdeal • (⊤ : Submodule R M) =
      ⊤ := by
  by_contra hne
  -- Otherwise a maximal submodule contains the trace; its simple quotient has a selected label.
  obtain ⟨N, hN, hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hne
  have : IsSimpleModule R (M ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  obtain ⟨j, ⟨a⟩⟩ := D.complete (ModuleCat.of R (M ⧸ N))
  let p : M ⟶ D.L j := ModuleCat.ofHom N.mkQ ≫ a.hom
  have : Epi (ModuleCat.ofHom N.mkQ) := (ModuleCat.epi_iff_surjective _).mpr N.mkQ_surjective
  have hp : Epi p := epi_comp _ _
  have hpN : N ≤ LinearMap.ker p.hom := fun x hx ↦ by
    have : N.mkQ x = 0 := by simpa using hx
    simp [p, this]
  have hj : K • (⊤ : Submodule R (D.L j)) ≠ ⊥ := by
    have h := congrArg (Submodule.map p.hom) hM
    rw [Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective p).mp hp)] at h
    have := IsSimpleModule.nontrivial R (D.L j)
    rw [h]
    exact top_ne_bot
  obtain ⟨f, hf⟩ := Projective.factors (D.projection j) p
  refine D.projection_ne_zero j (hf.symm.trans (ModuleCat.hom_ext ?_))
  exact LinearMap.range_le_ker_iff.mp
    (((D.range_le_traceIdeal_smul_top hj f).trans hle).trans hpN)

/-- The trace ideal of the simples which a two-sided ideal does not kill lies in that ideal. -/
theorem traceIdeal_setOf_le (K : TwoSidedIdeal R) :
    D.traceIdeal {j | K.asIdeal • (⊤ : Submodule R (D.L j)) ≠ ⊥} ≤ K := by
  rw [← TwoSidedIdeal.asIdeal_le_asIdeal, asIdeal_traceIdeal, Module.traceFamily_le_iff]
  intro j f
  -- The ideal fixes the simple head, hence the cover by superfluity of the cover map.
  have hj : K.asIdeal • (⊤ : Submodule R (D.P j)) = ⊤ := by
    by_contra hne
    have h := le_ker_of_ne_top_of_isSuperfluous_ker (D.cover j).isSuperfluous_ker hne
    rw [LinearMap.le_ker_iff_map, Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr (D.cover j).surjective] at h
    exact j.property h
  rw [← Submodule.map_top, ← hj, Submodule.map_smul'']
  exact Ideal.mul_le_left

/-- If some labels give the whole ring, then the ring is small relative to the universe of the
covering projectives. -/
theorem small_of_traceIdeal_eq_top (h : D.traceIdeal U = ⊤) : Small.{v} R := by
  classical
  have := D.finite
  have := Fintype.ofFinite U
  have ht : Module.trace R (DirectSum U fun j ↦ D.P j) R = ⊤ := by
    rw [Module.trace_directSum_left, ← Module.traceFamily_def, ← asIdeal_traceIdeal, h,
      TwoSidedIdeal.top_asIdeal]
  -- The ring is a quotient of a finite sum of covering projectives.
  obtain ⟨n, f, hf⟩ := (Module.trace_eq_top_iff_exists_surjective _ _ _).mp ht
  have : Small.{v} (DirectSum U fun j ↦ D.P j) :=
    small_map (DirectSum.linearEquivFunOnFintype R U fun j ↦ D.P j).toEquiv
  exact small_of_surjective hf

section Small

variable [Small.{v} R]

/-- **Idempotent ideals are trace ideals.** An idempotent two-sided ideal which is finitely
generated as a left ideal is the trace ideal of the labels of the simples it does not kill. -/
theorem traceIdeal_setOf_eq {K : TwoSidedIdeal R} (hK : K.asIdeal * K.asIdeal = K.asIdeal)
    (hfg : K.asIdeal.FG) :
    D.traceIdeal {j | K.asIdeal • (⊤ : Submodule R (D.L j)) ≠ ⊥} = K := by
  refine le_antisymm (D.traceIdeal_setOf_le K) ?_
  have := Module.Finite.iff_fg.mpr hfg
  let e := Shrink.linearEquiv.{v} R K.asIdeal
  let M := ModuleCat.of R (Shrink.{v} K.asIdeal)
  have : Module.Finite R M := Module.Finite.equiv e.symm
  have hM : K.asIdeal • (⊤ : Submodule R M) = ⊤ := by
    have h : K.asIdeal • (⊤ : Submodule R K.asIdeal) = ⊤ := by
      apply Submodule.map_injective_of_injective K.asIdeal.subtype_injective
      rw [Submodule.map_smul'', Submodule.map_subtype_top]
      exact hK
    have h' := congrArg (Submodule.map e.symm.toLinearMap) h
    rwa [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range] at h'
  have h := congrArg (Submodule.map (K.asIdeal.subtype.comp e.toLinearMap))
    (D.traceIdeal_smul_top_of_smul_top_eq_top hM)
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_subtype_top] at h
  exact TwoSidedIdeal.asIdeal_le_asIdeal.mp (h.ge.trans Ideal.mul_le_left)

/-- All labels together give the whole ring. -/
@[simp]
theorem traceIdeal_univ : D.traceIdeal Set.univ = ⊤ := by
  have ht : (⊤ : TwoSidedIdeal R).asIdeal = ⊤ := by simp
  refine top_le_iff.mp ((D.traceIdeal_setOf_eq (K := ⊤) ?_ ?_).ge.trans ?_)
  · rw [ht, Ideal.top_mul]
  · rw [ht]
    exact Module.Finite.fg_top (R := R) (M := R)
  · exact D.traceIdeal_le_traceIdeal_iff.mpr (Set.subset_univ _)

end Small

end TauCeti.LabelledCovers
