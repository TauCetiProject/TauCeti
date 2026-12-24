/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Lang
import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.NumberTheory.HeckeStacks.ADLV.GeneralLinear
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation

/-!
# Examples for the locus without modification

**Lang's theorem on the level is needed for a single orbit.** Let `T` be a group with an
endomorphism `φ` and a surjection `ε` onto the group `C₂` of order two with `ε ∘ φ = ε`. On `T × T`
consider the endomorphism `σ (x, y) = (φ y, φ x)` and the `σ`-stable subgroup `I` of the pairs with
`ε x = ε y`. Every element of `T × T` fixed by `σ` lies in `I`, so the coset space
`(T × T)^σ ⧸ I^σ` is one point. But the point locus for `b = w = 1` is all of `(T × T) ⧸ I`, which
has two points, and the `σ`-centralizer of `1`, the group `(T × T)^σ`, does not permute them
transitively.

For `p` odd this describes the restriction of scalars from `ℚ_{p²}` to `ℚ_p` of the norm-one torus
of a ramified quadratic extension of `ℚ_{p²}`. There `T` is the group of points of the norm-one
torus over the completed maximal unramified extension, `ε` is the Kottwitz map, the Frobenius `σ`
swaps the two factors, and `I` is the quasi-parahoric level whose component group is the diagonal
of `C₂ × C₂`.

**The multiplicative group.** For a uniformizer `π` of a nonarchimedean local field, the locus for
`b = π` and `w = 1` in `GL₁` is empty.

## References

* G. Pappas and M. Rapoport, *On integral local Shimura varieties*, J. Inst. Math. Jussieu 25
  (2026), for integral models with a disconnected quasi-parahoric level.
-/

public section

open Matrix MonoidHom MulAction TauCeti.ADLV TauCeti.MaxUnramifiedCompletion ValuativeRel

namespace TauCeti.Examples.NoModification

variable {T : Type*} [Group T] (φ : T →* T) (ε : T →* Multiplicative (ZMod 2))

/-- The endomorphism `(x, y) ↦ (φ y, φ x)` of `T × T`. -/
def swapEnd : T × T →* T × T :=
  (φ.comp (MonoidHom.snd T T)).prod (φ.comp (MonoidHom.fst T T))

@[simp]
theorem swapEnd_apply (g : T × T) : swapEnd φ g = (φ g.2, φ g.1) := by
  simp [swapEnd]

/-- The homomorphism `(x, y) ↦ ε x / ε y`. -/
noncomputable def diffHom : T × T →* Multiplicative (ZMod 2) :=
  ε.comp (MonoidHom.fst T T) / ε.comp (MonoidHom.snd T T)

/-- The pairs with `ε x = ε y`. -/
noncomputable abbrev diagLevel : Subgroup (T × T) := (diffHom ε).ker

variable {φ ε}

theorem diffHom_swapEnd (hε : ε.comp φ = ε) (g : T × T) :
    diffHom ε (swapEnd φ g) = diffHom ε g := by
  have h (x : T) : ε (φ x) = ε x := DFunLike.congr_fun hε x
  have key : ∀ a b : Multiplicative (ZMod 2), b / a = a / b := by decide
  simpa [diffHom, h] using key _ _

theorem mapsTo_swapEnd (hε : ε.comp φ = ε) :
    Set.MapsTo (swapEnd φ) (diagLevel ε) (diagLevel ε) := fun g hg ↦ by
  rw [SetLike.mem_coe, mem_ker, diffHom_swapEnd hε]
  exact hg

/-- Every fixed element lies in the level. -/
theorem fixedSubgroup_swapEnd_le (hε : ε.comp φ = ε) :
    fixedSubgroup (swapEnd φ) ≤ diagLevel ε := by
  rintro ⟨x, y⟩ h
  have hy : φ x = y := by simpa using congrArg Prod.snd (mem_fixedSubgroup.mp h)
  have hx : ε (φ x) = ε x := DFunLike.congr_fun hε x
  simp [mem_ker, diffHom, ← hy, hx]

/-- The point locus for `b = w = 1` is the whole coset space. -/
theorem locus_eq_univ (hε : ε.comp φ = ε) :
    affineDeligneLusztigPoints (swapEnd φ) (diagLevel ε) 1 1 = Set.univ := by
  refine Set.eq_univ_of_forall fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H g =>
  rw [mk_mem_affineDeligneLusztigPoints_one_iff (mapsTo_swapEnd hε), twistedConjugate_apply,
    mem_ker, map_mul, map_mul, diffHom_swapEnd hε]
  simp

/-- The locus has two points. -/
theorem natCard_locus (hε : ε.comp φ = ε) (hs : Function.Surjective ε) :
    Nat.card (affineDeligneLusztigPoints (swapEnd φ) (diagLevel ε) 1 1) = 2 := by
  have hd : Function.Surjective (diffHom ε) := fun a ↦ by
    obtain ⟨x, rfl⟩ := hs a
    exact ⟨(x, 1), by simp [diffHom]⟩
  rw [locus_eq_univ hε, Nat.card_univ, ← Subgroup.index_eq_card, Subgroup.index_ker,
    range_eq_top.mpr hd]
  simp

/-- The `σ`-centralizer of `1` does not act transitively on the locus. -/
theorem not_isPretransitive (hε : ε.comp φ = ε) (hs : Function.Surjective ε) :
    ¬ IsPretransitive (@stabilizer _ _ _ (swapEnd φ).twistedConjAction 1)
      (affineDeligneLusztigSubMulAction (swapEnd φ) (diagLevel ε) 1 1) := by
  intro h
  -- the centralizer lies in the normal subgroup `I`, so it fixes every coset of `I`
  have hfix (j : @stabilizer _ _ _ (swapEnd φ).twistedConjAction 1)
      (q : affineDeligneLusztigSubMulAction (swapEnd φ) (diagLevel ε) 1 1) : j • q = q := by
    obtain ⟨j, hj⟩ := j
    refine Subtype.ext ?_
    rw [mem_stabilizer_twistedConjAction_iff, mul_one, mul_inv_eq_one] at hj
    have hjI : j ∈ diagLevel ε := fixedSubgroup_swapEnd_le hε (mem_fixedSubgroup.mpr hj.symm)
    rw [SubMulAction.val_smul, Subgroup.mk_smul, smul_quotient_eq_self_of_mem hjI]
  have hsub : Subsingleton (affineDeligneLusztigPoints (swapEnd φ) (diagLevel ε) 1 1) := by
    rw [← coe_affineDeligneLusztigSubMulAction]
    exact ⟨fun q q' ↦ by
      obtain ⟨j, hj⟩ := h.exists_smul_eq q q'
      exact (hfix j q).symm.trans hj⟩
  have h2 := natCard_locus hε hs
  have := Nat.finite_of_card_ne_zero (h2.trans_ne two_ne_zero)
  exact absurd (h2.ge.trans (Finite.card_le_one_iff_subsingleton.mpr hsub)) (by decide)

/-- The hypotheses are satisfied by `T = C₂` with the identity maps. -/
example : Nat.card (affineDeligneLusztigPoints
    (swapEnd (MonoidHom.id (Multiplicative (ZMod 2)))) (diagLevel (MonoidHom.id _)) 1 1) = 2 :=
  natCard_locus rfl Function.surjective_id

/-- For `GL₁` and a uniformizer `π` of a local field, the locus for `b = π` and `w = 1` is empty. -/
example {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {π : Eˣ} (hπ : IsUniformizer E π) :
    affineDeligneLusztigPoints
      (GeneralLinearGroup.map (n := Fin 1) (frobenius E : Breve E →+* Breve E))
      (HeckeRing.GLn.integralGL 𝒪[Breve E] (Breve E) (Fin 1))
      (GeneralLinearGroup.scalar (Fin 1) (Units.map (algebraMap E (Breve E) : E →* Breve E) π)) 1 =
        ∅ :=
  affineDeligneLusztigPoints_integralGL_one_eq_empty <| by
    simpa using (isUniformizer_algebraMap hπ).val_lt_one.ne

end TauCeti.Examples.NoModification
