/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix
import TauCeti.GroupTheory.Commensurable.Inf
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The Hecke pair of unitary similitudes and a principal level

Let `E` be a CM field, `n` a finite type, `GU ⊆ GL_n(𝔸_f)` the unitary similitudes with rational
multipliers (`TauCeti.unitarySimilitudes`), `GU⁺ ⊆ GU` the monoid of those with integral inverse
(`TauCeti.unitarySimilitudesPlus`) and `K(𝔑) = GU ∩ K_{GL}(𝔑)` the principal level of an
ideal `𝔑` of `𝓞 E` (`TauCeti.similitudePrincipalLevel`), where `K_{GL}(𝔑)` is the principal
congruence level of `GL_n(𝔸_f)`.

Every element of `GU` commensurates `K(𝔑)`: for `𝔑 ≠ ⊥` the level `K_{GL}(𝔑)` is compact and
open in `GL_n(𝔸_f)`, so the whole of `GL_n(𝔸_f)` commensurates it, and an element of `GU`
commensurates its intersection with `GU`; `K(⊥)` is trivial. As `K(𝔑) ⊆ GU⁺`, both
`(GU, K(𝔑))` and `(GU⁺, K(𝔑))` are Hecke pairs, so every double coset `K(𝔑) g K(𝔑)` with
`g ∈ GU` is a finite union of cosets `h K(𝔑)`.

## Main results

* `TauCeti.unitarySimilitudes_le_commensurator_similitudePrincipalLevel`: `GU` commensurates
  `K(𝔑)`.
* `TauCeti.similitudePrincipalLevel_le_unitarySimilitudesPlus`: `K(𝔑) ⊆ GU⁺`.
* `TauCeti.isHeckeTriple_unitarySimilitudes_similitudePrincipalLevel`,
  `TauCeti.isHeckeTriple_unitarySimilitudesPlus_similitudePrincipalLevel`: the Hecke pairs
  `(GU, K(𝔑))` and `(GU⁺, K(𝔑))`.
* `TauCeti.finite_decompQuotient_similitudePrincipalLevel`,
  `TauCeti.finite_image_mk_doubleCoset_similitudePrincipalLevel`: `K(𝔑) g K(𝔑)` is a finite
  union of cosets `h K(𝔑)` for `g ∈ GU`.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  it descends from https://github.com/lsernau/grh-lean): the monoid `New.Variety.GUPlus`
  (`src/Lib/Shimura/Uniformisation/AdelicFrames.lean`), the level `New.Variety.levelGU`
  (`src/Lib/Shimura/HeckeTower/HeckeData.lean`) and the common level for finitely many conjugates
  `New.Variety.exists_level_conj_mem` (`src/Lib/Shimura/HeckeTower/Model.lean`). The source does
  not form the Hecke pair; here it follows from compactness and openness of the principal
  congruence levels of `GL_n(𝔸_f)`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Subgroup.Commensurable
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- **Unitary similitudes commensurate the principal level**: every `g ∈ GU` commensurates
`K(𝔑)`. -/
theorem unitarySimilitudes_le_commensurator_similitudePrincipalLevel (𝔑 : Ideal (𝓞 E)) :
    unitarySimilitudes E n ≤ commensurator (similitudePrincipalLevel E n 𝔑) := by
  rcases eq_or_ne 𝔑 ⊥ with rfl | h𝔑
  · -- `K(⊥)` is trivial, and every conjugate of the trivial subgroup is trivial.
    intro g _
    rw [similitudePrincipalLevel_bot, commensurator_mem_iff, Subgroup.smul_bot]
  -- `K(𝔑)` is `GU ⊓ K_{GL}(𝔑)` by definition.
  have hK : similitudePrincipalLevel E n 𝔑 = unitarySimilitudes E n ⊓ principalLevel E n 𝔑 :=
    SetLike.ext fun _ ↦ mem_similitudePrincipalLevel_iff
  rw [hK]
  refine le_trans ?_ (inf_commensurator_le _ _)
  rw [commensurator_eq_top_of_isCompact_of_isOpen (isCompact_principalLevel E n 𝔑)
    (isOpen_principalLevel E n h𝔑), inf_top_eq]

/-- The principal level lies in `GU⁺`: an element of `K(𝔑)` has integral inverse. -/
theorem similitudePrincipalLevel_le_unitarySimilitudesPlus (𝔑 : Ideal (𝓞 E)) :
    (similitudePrincipalLevel E n 𝔑).toSubmonoid ≤ unitarySimilitudesPlus E n := fun _ hg ↦
  let ⟨hGU, _, hinv, _⟩ := mem_similitudePrincipalLevel_iff_forall.mp hg
  mem_unitarySimilitudesPlus_iff.mpr ⟨hGU, hinv⟩

/-- **The Hecke pair `(GU, K(𝔑))`**: the principal level `K(𝔑)` and the group `GU`
of unitary similitudes form a Hecke pair. -/
instance isHeckeTriple_unitarySimilitudes_similitudePrincipalLevel (𝔑 : Ideal (𝓞 E)) :
    IsHeckeTriple (unitarySimilitudes E n).toSubmonoid (similitudePrincipalLevel E n 𝔑)
      (similitudePrincipalLevel E n 𝔑) :=
  .of_diagonal (similitudePrincipalLevel_le 𝔑)
    (unitarySimilitudes_le_commensurator_similitudePrincipalLevel 𝔑)

/-- **The Hecke pair `(GU⁺, K(𝔑))`**: the principal level `K(𝔑)` and the monoid
`GU⁺` of unitary similitudes with integral inverse form a Hecke pair. -/
instance isHeckeTriple_unitarySimilitudesPlus_similitudePrincipalLevel (𝔑 : Ideal (𝓞 E)) :
    IsHeckeTriple (unitarySimilitudesPlus E n) (similitudePrincipalLevel E n 𝔑)
      (similitudePrincipalLevel E n 𝔑) :=
  .of_diagonal (similitudePrincipalLevel_le_unitarySimilitudesPlus 𝔑)
    (unitarySimilitudesPlus_le.trans
      (unitarySimilitudes_le_commensurator_similitudePrincipalLevel 𝔑))

/-- **Double cosets of the principal level decompose into finitely many cosets**: for `g ∈ GU`,
the decomposition quotient `K(𝔑) ⧸ (K(𝔑) ∩ g K(𝔑) g⁻¹)`, which indexes the left cosets of `K(𝔑)`
in `K(𝔑) g K(𝔑)`, is finite. -/
theorem finite_decompQuotient_similitudePrincipalLevel (𝔑 : Ideal (𝓞 E)) {g : GL n 𝔸ᶠ[E]}
    (hg : g ∈ unitarySimilitudes E n) :
    Finite (DoubleCoset.DecompQuotient (similitudePrincipalLevel E n 𝔑)
      (similitudePrincipalLevel E n 𝔑) g) := by
  have := (IsHeckeTriple.commensurable_conjAct_right (H₁ := similitudePrincipalLevel E n 𝔑)
    (H₂ := similitudePrincipalLevel E n 𝔑) (⟨g, hg⟩ : (unitarySimilitudes E n).toSubmonoid)).1
  infer_instance

/-- **Double cosets of the principal level are finite unions of cosets**: for `g ∈ GU`, the
double coset `K(𝔑) g K(𝔑)` meets only finitely many left cosets `h K(𝔑)`. -/
theorem finite_image_mk_doubleCoset_similitudePrincipalLevel (𝔑 : Ideal (𝓞 E)) {g : GL n 𝔸ᶠ[E]}
    (hg : g ∈ unitarySimilitudes E n) :
    ((QuotientGroup.mk : GL n 𝔸ᶠ[E] → GL n 𝔸ᶠ[E] ⧸ similitudePrincipalLevel E n 𝔑) ''
      DoubleCoset.doubleCoset g (similitudePrincipalLevel E n 𝔑)
        (similitudePrincipalLevel E n 𝔑)).Finite :=
  (Subgroup.isCosetSystem_out_mul _ _ g).finite_iff.mp
    (finite_decompQuotient_similitudePrincipalLevel 𝔑 hg)

end TauCeti
