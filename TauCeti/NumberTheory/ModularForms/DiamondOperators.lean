/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import TauCeti.NumberTheory.ModularForms.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Units
public import TauCeti.NumberTheory.ModularForms.SlashActionRat
import TauCeti.Algebra.Group.Semiconj
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Diamond operators and modular forms with character

The diamond operators `⟨d⟩` on modular and cusp forms for `Γ₁(N)`, and the nebentypus
character spaces `M_k(Γ₁(N), χ)` and `S_k(Γ₁(N), χ)` they cut out.

Since `Γ₁(N)` is normal in `Γ₀(N)` with quotient `(ZMod N)ˣ` (via the lower-right entry, the
map `CongruenceSubgroup.Gamma0Map`), slashing by any lift of `d ∈ (ZMod N)ˣ` is a well-defined
linear endomorphism of `M_k(Γ₁(N))` and of `S_k(Γ₁(N))`: the diamond operator `⟨d⟩`, packaged
as monoid homomorphisms `diamondOpHom` and `diamondOpCuspHom` into the endomorphism algebras.
The character space `modFormCharSpace k χ` (resp. `cuspFormCharSpace k χ`) is the simultaneous
`χ`-eigenspace of the diamond operators, a `Submodule` of Mathlib's `ModularForm` — not a new
bundled type — and membership in it is equivalent to the classical nebentypus transformation
law `f ∣[k] γ = χ(d_γ) • f` for `γ ∈ Γ₀(N)` (`mem_modFormCharSpace_iff_nebentypus`).

Since the diamond operators preserve the cusp forms, any complement of the cusp forms in
`M_k(Γ₁(N))` that is stable under the diamond operators has a projection commuting with them,
and therefore splits each nebentypus space `M_k(N, χ)` against the image of `S_k(N, χ)`.

Ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/HeckeRIngs/GL2/Gamma1Pair.lean`, Chris Birkbeck). The character spaces are
eigenspaces inside a `Submodule`, not a re-founded slash action with a built-in character. The
Hecke pair `(Γ₁(N), Δ₁(N))` from the same source file is not ported here.

## Main definitions

* `(CongruenceSubgroup.Gamma0Map N).toHomUnits` (Mathlib): the lower-right entry as a
  `Γ₀(N) →* (ZMod N)ˣ`.
* `diamondOp`/`diamondOpCusp`: the diamond operator `⟨d⟩` for `d : (ZMod N)ˣ`, a linear
  endomorphism of `ModularForm ((Gamma1 N).map (mapGL ℝ)) k` resp. `CuspForm _ k`, evaluated
  by `coe_diamondOp`/`coe_diamondOpCusp` as slashing by any representative.
* `diamondOpHom`/`diamondOpCuspHom`: the diamond operators as monoid homomorphisms into the
  endomorphism algebras.
* `diamondOpNat`/`diamondOpCuspNat`: the same operator indexed by a natural number, `⟨n⟩` of
  Diamond–Shurman §5.3, extended by zero when `n` is not coprime to `N`.
* `modFormCharSpace`/`cuspFormCharSpace`: the nebentypus character spaces `M_k(Γ₁(N), χ)` and
  `S_k(Γ₁(N), χ)`, cut out as simultaneous diamond eigenspaces.
* `functionCharSpace`: the `χ`-invariant functions `ℍ → ℂ` for `Γ₀(N)`, the nebentypus relation
  on plain functions.

## Main results

* `TauCeti.CuspForm.qExpansion_diamondOpCusp_of_mem_cuspFormCharSpace`: each diamond operator
  scales the full series of a character eigenform at every positive strict period.
* `mem_modFormCharSpace_iff_nebentypus`/`mem_cuspFormCharSpace_iff_nebentypus`: membership in the
  character space is the classical nebentypus relation `f ∣[k] g = χ(d_g) • f` for all
  `g ∈ Γ₀(N)`.
* `exists_mem_cuspFormCharSpace_coe_eq_pow`: for `n ≠ 0`, the `n`-th power of a cusp form in
  `S_k(Γ₁(N), χ)` is a cusp form in `S_{n k}(Γ₁(N), χ ^ n)`.
* `pow_mem_modFormCharSpace`, `mul_mem_modFormCharSpace`,
  `mulModularForm_mem_cuspFormCharSpace`: nebentypus is multiplicative,
  `g ^ n ∈ M_{n l}(Γ₁(N), ψ ^ n)`, `f g ∈ M_{k + l}(Γ₁(N), χ ψ)` for modular forms `f`, and
  `f g ∈ S_{k + l}(Γ₁(N), χ ψ)` for a cusp form `f`.
* `coe_mem_functionCharSpace_iff`, `coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace`: a
  modular or cusp form has nebentypus `χ` exactly when its underlying function lies in
  `functionCharSpace k χ`.
* `slash_mapGL_eq_smul_of_mem_functionCharSpace`,
  `slash_mapGL_eq_self_of_mem_functionCharSpace_of_mem_Gamma1`,
  `slash_eq_self_of_mem_functionCharSpace`,
  `slash_mapGL_eq_of_mem_functionCharSpace_of_dvd_sub`: a `χ`-invariant function is scaled by
  `χ(d_g)` under `g ∈ Γ₀(N)`, is invariant under `Γ₁(N)`, also read in `GL(2, ℝ)`, and so has a
  slash by a matrix of `SL(2, ℤ)` that depends only on the lower row modulo `N`.
* `slash_mapGL_eq_diamondOpNat`/`slash_mapGL_eq_diamondOpCuspNat`: rational slashing by a
  suitable `Γ₀(N)` representative is the corresponding natural-indexed diamond operator;
  `slash_mapGL_gamma0Twist_eq_diamondOpNat` and its cusp counterpart specialize to the explicit
  Bézout representative.
* `cuspToModFormCharSpace`: the inclusion `S_k(N, χ) → M_k(N, χ)` that the coercion induces,
  along which a statement about modular forms specialises to cusp forms.
* `diamondOp_coe_cuspForm`, `coe_mem_modFormCharSpace_iff`: the diamond operators, and hence the
  character spaces, commute with the coercion `S_k(Γ₁(N)) → M_k(Γ₁(N))`; a cusp form is a
  `χ`-form exactly when the modular form underlying it is.
* `diamondOpNat_apply_of_mem_modFormCharSpace`, `diamondOpCuspNat_apply_of_mem_cuspFormCharSpace`:
  natural-number diamond operators act by `χ(n)` when `n` is coprime to `N` and vanish otherwise on
  `M_k(Γ₁(N), χ)` and `S_k(Γ₁(N), χ)`.
* `eq_of_mem_modFormCharSpace_of_ne_zero`, `eq_of_mem_cuspFormCharSpace_of_ne_zero`: a nonzero
  modular or cusp form determines its nebentypus.
* `slash_mapGL_eq_self_of_comp_of_mem_modFormCharSpace`,
  `slash_mapGL_eq_self_of_comp_of_mem_cuspFormCharSpace`: a matrix of `Γ₀(N)` whose lower-right
  entry is `1` modulo a divisor `M` acts trivially on a form whose character is pulled back from
  modulus `M`.
* `mem_range_cuspToModFormCharSpace_iff`: the image of `S_k(N, χ)` in `M_k(N, χ)` consists of the
  forms of nebentypus `χ` that are cusp forms.
* `commute_projection_diamondOp`, `projection_mem_modFormCharSpace`: the projection onto a
  diamond-stable complement of the cusp forms commutes with the diamond operators, so it
  preserves each nebentypus space.
* `isCompl_comap_subtype_range_cuspToModFormCharSpace`: a diamond-stable complement of the cusp
  forms in `M_k(Γ₁(N))` splits each `M_k(N, χ)` against the image of `S_k(N, χ)`.

## References

* Miyake, *Modular forms*, §4.5
* Diamond–Shurman, *A first course in modular forms*, §5.1 and §5.3
* `diamondOp_coe_cuspForm` and `coe_mem_modFormCharSpace_iff` adapt
  [AINTLIB](https://github.com/CBirkbeck/AINTLIB) commit
  `2baa76f742bdb4fb8ee323fabba41203bd390e08`, Apache-2.0, Chris Birkbeck,
  `LeanModularForms/HeckeRIngs/GL2/Unified/NebentypusHeckeRingHom.lean`, declarations
  `cuspFormCharSpace_toModularForm'_mem` and `cuspFormCharSpace_of_toModularForm'_mem`. Those
  are two one-way statements about AINTLIB's own `CuspForm.toModularForm'`; here they are one
  `iff` through mathlib's coercion, which this repository uses instead.
* `functionCharSpace` adapts `gamma0TwistedInvariantFunctionSubmodule` from
  [AINTLIB](https://github.com/CBirkbeck/AINTLIB) commit
  `2baa76f742bdb4fb8ee323fabba41203bd390e08`, Apache-2.0, Chris Birkbeck,
  `LeanModularForms/HeckeRIngs/GL2/Unified/TwistedHeckeRing.lean`. The source's
  `IsGamma0TwistedInvariant` predicate is not reproduced: its relation is already the right-hand
  side of `mem_modFormCharSpace_iff_nebentypus`, and it is the carrier here.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane

open scoped MatrixGroups ModularForm

variable {N : ℕ}

open CongruenceSubgroup

namespace TauCeti

/-- Pointwise formula for the translated-and-transported modular form underlying
`diamondOpAux`. -/
private lemma mcast_translate_apply (k : ℤ) (g : ↥(Gamma0 N))
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (z : ℍ) :
    (ModularForm.mcast rfl (ModularForm.translate f (mapGL ℝ (g : SL(2, ℤ))))
      (Gamma1_map_inv_conjAct_eq g).symm) z = (⇑f ∣[k] mapGL ℝ (g : SL(2, ℤ))) z :=
  (ModularForm.mcast_apply rfl (ModularForm.translate f (mapGL ℝ (g : SL(2, ℤ))))
    (Gamma1_map_inv_conjAct_eq g).symm z).trans (congr_fun (ModularForm.coe_translate f _) z)

/-- Pointwise formula for the translated-and-transported cusp form underlying
`diamondOpCuspAux`. -/
private lemma cusp_mcast_translate_apply (k : ℤ) (g : ↥(Gamma0 N))
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (z : ℍ) :
    (CuspForm.mcast rfl (CuspForm.translate f (mapGL ℝ (g : SL(2, ℤ))))
      (Gamma1_map_inv_conjAct_eq g).symm) z = (⇑f ∣[k] mapGL ℝ (g : SL(2, ℤ))) z :=
  (CuspForm.mcast_apply rfl (CuspForm.translate f (mapGL ℝ (g : SL(2, ℤ))))
    (Gamma1_map_inv_conjAct_eq g).symm z).trans (congr_fun (CuspForm.coe_translate f _) z)

-- The diamond operator at a chosen representative: for `g ∈ Gamma0 N`, translation by
-- `mapGL ℝ g` lands at the conjugated level, which `Gamma1_map_inv_conjAct_eq` identifies
-- with the original one.
private noncomputable def diamondOpAux (k : ℤ) (g : ↥(Gamma0 N)) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] ModularForm ((Gamma1 N).map (mapGL ℝ)) k where
  toFun f :=
    ModularForm.mcast rfl (ModularForm.translate f (mapGL ℝ (g : SL(2, ℤ))))
      (Gamma1_map_inv_conjAct_eq g).symm
  map_add' f₁ f₂ := by
    ext z
    exact congr_fun (SlashAction.add_slash k (mapGL ℝ (g : SL(2, ℤ))) ⇑f₁ ⇑f₂) z
  map_smul' c f := by
    refine ModularForm.ext fun z ↦ ((mcast_translate_apply k g (c • f) z).trans ?_).trans
      (congrArg (fun w : ℂ ↦ c • w) (mcast_translate_apply k g f z)).symm
    rw [FunLike.coe_smul, ModularForm.smul_slash]
    simp

/-- Slash-transport for `Γ₁(N)`-invariant functions: if `f` is invariant under
`(Gamma1 N).map (mapGL ℝ)` and `Gamma0Map N g₁ = Gamma0Map N g₂`, then
`f ∣[k] g₁ = f ∣[k] g₂`. -/
lemma slash_eq_of_Gamma0Map_eq {k : ℤ} {f : UpperHalfPlane → ℂ}
    (hf : ∀ γ ∈ (Gamma1 N).map (mapGL ℝ), f ∣[k] γ = f)
    (g₁ g₂ : ↥(Gamma0 N)) (heq : Gamma0Map N g₁ = Gamma0Map N g₂) :
    f ∣[k] mapGL ℝ (g₁ : SL(2, ℤ)) = f ∣[k] mapGL ℝ (g₂ : SL(2, ℤ)) := by
  -- the ascription pins the factor-through-g₂ regrouping; no rewriting lemma produces it
  rw [show (g₁ : SL(2, ℤ)) = ((g₁ : SL(2, ℤ)) * (g₂ : SL(2, ℤ))⁻¹) * (g₂ : SL(2, ℤ)) by group,
    map_mul, SlashAction.slash_mul,
    hf _ (Subgroup.mem_map.mpr ⟨_, mul_inv_mem_Gamma1_of_Gamma0Map_eq g₁ g₂ heq, rfl⟩)]

-- The diamond operator depends only on the `Gamma0Map` value.
private theorem diamondOpAux_eq_of_Gamma0Map_eq (k : ℤ) (g₁ g₂ : ↥(Gamma0 N))
    (heq : Gamma0Map N g₁ = Gamma0Map N g₂) : diamondOpAux k g₁ = diamondOpAux k g₂ := by
  ext f z
  exact congr_fun (slash_eq_of_Gamma0Map_eq
    (fun _ hγ ↦ SlashInvariantFormClass.slash_action_eq f _ hγ) g₁ g₂ heq) z

/-- The diamond operator `⟨d⟩` on modular forms for `Gamma1 N`, indexed by
`d : (ZMod N)ˣ`. -/
noncomputable def diamondOp (k : ℤ) (d : (ZMod N)ˣ) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] ModularForm ((Gamma1 N).map (mapGL ℝ)) k :=
  diamondOpAux k (Gamma0Map_toHomUnits_surjective d).choose

-- `diamondOp` equals `diamondOpAux` on any representative with the right image.
private theorem diamondOp_eq_diamondOpAux (k : ℤ) (d : (ZMod N)ˣ) (g : ↥(Gamma0 N))
    (hg : (Gamma0Map N).toHomUnits g = d) : diamondOp k d = diamondOpAux k g :=
  diamondOpAux_eq_of_Gamma0Map_eq k _ g
    (congrArg Units.val ((Gamma0Map_toHomUnits_surjective d).choose_spec.trans hg.symm))

/-- Evaluation of the diamond operator: at any representative `g ∈ Γ₀(N)` with lower-right
entry `d`, the diamond operator `⟨d⟩` is slashing by `g`. -/
theorem coe_diamondOp (k : ℤ) (d : (ZMod N)ˣ) (g : ↥(Gamma0 N))
    (hg : (Gamma0Map N).toHomUnits g = d) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(diamondOp k d f) = ⇑f ∣[k] mapGL ℝ (g : SL(2, ℤ)) := by
  rw [diamondOp_eq_diamondOpAux k d g hg]
  exact funext (mcast_translate_apply k g f)

/-- The diamond operator at `1` is the identity. -/
@[simp]
theorem diamondOp_one (k : ℤ) : diamondOp (N := N) k 1 = LinearMap.id := by
  rw [diamondOp_eq_diamondOpAux k 1 1 (map_one _)]
  ext f z
  -- state the unfolded slash of the coercion so `slash_one` applies
  change (⇑f ∣[k] mapGL ℝ (1 : SL(2, ℤ))) z = f z
  simp only [map_one, SlashAction.slash_one]

/-- Diamond operators compose: `⟨d₁ * d₂⟩ = ⟨d₁⟩ ∘ ⟨d₂⟩`. -/
theorem diamondOp_mul (k : ℤ) (d₁ d₂ : (ZMod N)ˣ) :
    diamondOp k (d₁ * d₂) = (diamondOp k d₁).comp (diamondOp k d₂) := by
  obtain ⟨g₁, hg₁⟩ := Gamma0Map_toHomUnits_surjective (N := N) d₁
  obtain ⟨g₂, hg₂⟩ := Gamma0Map_toHomUnits_surjective (N := N) d₂
  rw [diamondOp_eq_diamondOpAux k (d₁ * d₂) (g₂ * g₁) (by simp [map_mul, hg₁, hg₂, mul_comm]),
    diamondOp_eq_diamondOpAux k d₁ g₁ hg₁, diamondOp_eq_diamondOpAux k d₂ g₂ hg₂]
  ext f z
  -- state the unfolded slash of the coercion so `slash_mul` applies
  change (⇑f ∣[k] mapGL ℝ ((g₂ : SL(2, ℤ)) * (g₁ : SL(2, ℤ)))) z =
    ((⇑f ∣[k] mapGL ℝ (g₂ : SL(2, ℤ))) ∣[k] mapGL ℝ (g₁ : SL(2, ℤ))) z
  rw [map_mul, SlashAction.slash_mul]

/-- The diamond operator as a monoid homomorphism `(ZMod N)ˣ →* Module.End ℂ (...)`. -/
noncomputable def diamondOpHom (k : ℤ) :
    (ZMod N)ˣ →* Module.End ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) where
  toFun := diamondOp k
  map_one' := diamondOp_one k
  map_mul' := diamondOp_mul k

@[simp]
lemma diamondOpHom_apply (k : ℤ) (d : (ZMod N)ˣ) :
    diamondOpHom k d = diamondOp k d := (rfl)

-- Auxiliary form of the cusp-form diamond operator: translation by a fixed
-- `Γ₀(N)`-representative, before descending to the `Γ₀(N)/Γ₁(N)`-quotient.
private noncomputable def diamondOpCuspAux (k : ℤ) (g : ↥(Gamma0 N)) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] CuspForm ((Gamma1 N).map (mapGL ℝ)) k where
  toFun f :=
    CuspForm.mcast rfl (CuspForm.translate f (mapGL ℝ (g : SL(2, ℤ))))
      (Gamma1_map_inv_conjAct_eq g).symm
  map_add' f₁ f₂ := by
    ext z
    exact congr_fun (SlashAction.add_slash k (mapGL ℝ (g : SL(2, ℤ))) ⇑f₁ ⇑f₂) z
  map_smul' c f := by
    refine CuspForm.ext fun z ↦ ((cusp_mcast_translate_apply k g (c • f) z).trans ?_).trans
      (congrArg (fun w : ℂ ↦ c • w) (cusp_mcast_translate_apply k g f z)).symm
    rw [FunLike.coe_smul, ModularForm.smul_slash]
    simp

-- Well-definedness for the cusp-form diamond operator.
private theorem diamondOpCuspAux_eq_of_Gamma0Map_eq (k : ℤ) (g₁ g₂ : ↥(Gamma0 N))
    (heq : Gamma0Map N g₁ = Gamma0Map N g₂) :
    diamondOpCuspAux k g₁ = diamondOpCuspAux k g₂ := by
  ext f z
  exact congr_fun (slash_eq_of_Gamma0Map_eq
    (fun _ hγ ↦ SlashInvariantFormClass.slash_action_eq f _ hγ) g₁ g₂ heq) z

/-- The cusp-form diamond operator indexed by `d : (ZMod N)ˣ`. -/
noncomputable def diamondOpCusp (k : ℤ) (d : (ZMod N)ˣ) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  diamondOpCuspAux k (Gamma0Map_toHomUnits_surjective d).choose

-- `diamondOpCusp` equals `diamondOpCuspAux` on any representative.
private theorem diamondOpCusp_eq_diamondOpCuspAux (k : ℤ) (d : (ZMod N)ˣ) (g : ↥(Gamma0 N))
    (hg : (Gamma0Map N).toHomUnits g = d) :
    diamondOpCusp k d = diamondOpCuspAux k g :=
  diamondOpCuspAux_eq_of_Gamma0Map_eq k _ g
    (congrArg Units.val ((Gamma0Map_toHomUnits_surjective d).choose_spec.trans hg.symm))

/-- Evaluation of the cusp-form diamond operator: at any representative `g ∈ Γ₀(N)` with
lower-right entry `d`, the diamond operator `⟨d⟩` is slashing by `g`. -/
theorem coe_diamondOpCusp (k : ℤ) (d : (ZMod N)ˣ) (g : ↥(Gamma0 N))
    (hg : (Gamma0Map N).toHomUnits g = d) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(diamondOpCusp k d f) = ⇑f ∣[k] mapGL ℝ (g : SL(2, ℤ)) := by
  rw [diamondOpCusp_eq_diamondOpCuspAux k d g hg]
  exact funext (cusp_mcast_translate_apply k g f)

/-- The cusp diamond operator at `1` is the identity. -/
@[simp]
theorem diamondOpCusp_one (k : ℤ) : diamondOpCusp (N := N) k 1 = LinearMap.id := by
  rw [diamondOpCusp_eq_diamondOpCuspAux k 1 1 (map_one _)]
  ext f z
  -- state the unfolded slash of the coercion so `slash_one` applies
  change (⇑f ∣[k] mapGL ℝ (1 : SL(2, ℤ))) z = f z
  simp only [map_one, SlashAction.slash_one]

/-- Cusp diamond operators compose multiplicatively. -/
theorem diamondOpCusp_mul (k : ℤ) (d₁ d₂ : (ZMod N)ˣ) :
    diamondOpCusp k (d₁ * d₂) = (diamondOpCusp k d₁).comp (diamondOpCusp k d₂) := by
  obtain ⟨g₁, hg₁⟩ := Gamma0Map_toHomUnits_surjective (N := N) d₁
  obtain ⟨g₂, hg₂⟩ := Gamma0Map_toHomUnits_surjective (N := N) d₂
  rw [diamondOpCusp_eq_diamondOpCuspAux k (d₁ * d₂) (g₂ * g₁)
      (by simp [map_mul, hg₁, hg₂, mul_comm]),
    diamondOpCusp_eq_diamondOpCuspAux k d₁ g₁ hg₁, diamondOpCusp_eq_diamondOpCuspAux k d₂ g₂ hg₂]
  ext f z
  -- state the unfolded slash of the coercion so `slash_mul` applies
  change (⇑f ∣[k] mapGL ℝ ((g₂ : SL(2, ℤ)) * (g₁ : SL(2, ℤ)))) z =
    ((⇑f ∣[k] mapGL ℝ (g₂ : SL(2, ℤ))) ∣[k] mapGL ℝ (g₁ : SL(2, ℤ))) z
  rw [map_mul, SlashAction.slash_mul]

/-- The cusp-form diamond operator as a monoid homomorphism. -/
noncomputable def diamondOpCuspHom (k : ℤ) :
    (ZMod N)ˣ →* Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) where
  toFun := diamondOpCusp k
  map_one' := diamondOpCusp_one k
  map_mul' := diamondOpCusp_mul k

@[simp]
lemma diamondOpCuspHom_apply (k : ℤ) (d : (ZMod N)ˣ) :
    diamondOpCuspHom k d = diamondOpCusp k d := (rfl)

/-- The nebentypus character space `S_k(Γ₁(N), χ)`: cusp forms on which every
diamond operator `⟨d⟩` acts by the scalar `χ(d)`. -/
noncomputable def cuspFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  ⨅ d : (ZMod N)ˣ, Module.End.eigenspace (diamondOpCuspHom k d) (↑(χ d))

/-- Defining equation for the sealed `cuspFormCharSpace`: it is the joint eigenspace of the
diamond operators. -/
lemma cuspFormCharSpace_def (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    cuspFormCharSpace k χ =
      ⨅ d : (ZMod N)ˣ, Module.End.eigenspace (diamondOpCuspHom k d) (↑(χ d)) := (rfl)

/-- Membership in `S_k(Γ₁(N), χ)`: `f` is in the `χ`-eigenspace iff
`⟨d⟩ f = χ(d) • f` for every `d ∈ (ZMod N)ˣ`. -/
@[simp]
theorem mem_cuspFormCharSpace_iff (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) : f ∈ cuspFormCharSpace k χ ↔
    ∀ d : (ZMod N)ˣ, diamondOpCuspHom k d f = (↑(χ d) : ℂ) • f := by
  simp only [cuspFormCharSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- Diamond operators act by `χ(d)` on elements of `S_k(Γ₁(N), χ)`. Not `@[simp]`: `χ`
occurs only in the hypothesis and the right-hand side, so `simp` cannot infer it. -/
theorem diamondOpCusp_apply_of_mem_cuspFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (d : (ZMod N)ˣ) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k χ) :
    diamondOpCusp k d f = (↑(χ d) : ℂ) • f :=
  (mem_cuspFormCharSpace_iff k χ f).mp hf d

/-- On a character space, a diamond operator scales the whole `q`-expansion by the
character value at every positive strict period. -/
theorem CuspForm.qExpansion_diamondOpCusp_of_mem_cuspFormCharSpace {k : ℤ}
    {χ : (ZMod N)ˣ →* ℂˣ} {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k χ) (d : (ZMod N)ˣ) {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods) :
    qExpansion h (diamondOpCusp k d f) = (χ d : ℂ) • qExpansion h f := by
  rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace _ _ d hf, FunLike.coe_smul,
    _root_.ModularForm.qExpansion_smul hh hΓ]

/-- Compatibility with every diamond translate includes the ordinary expansion at infinity. -/
theorem qExpansion_eq_map_of_diamondOpCusp_eq_map {k : ℤ} {σ : ℂ →+* ℂ}
    {f F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hd : ∀ d : (ZMod N)ˣ, qExpansion 1 (diamondOpCusp k d F) =
      PowerSeries.map σ (qExpansion 1 (diamondOpCusp k d f))) :
    qExpansion 1 F = PowerSeries.map σ (qExpansion 1 f) := by
  simpa only [diamondOpCusp_one, LinearMap.id_apply] using hd 1

/-- If a coefficient map intertwines the expansions of all diamond translates, it transports
the nebentypus of a cusp form by composition with the induced map on units.
The argument follows David Kurniadi Angdinata's Apache-2.0
[LeanBridge](https://github.com/CBirkbeck/LeanBridge) proof in `GaloisAction/Gamma1.lean`,
commit `ac7c63720660`. -/
theorem mem_cuspFormCharSpace_of_qExpansion_diamond_eq_map {k : ℤ} (σ : ℂ →+* ℂ)
    {χ : (ZMod N)ˣ →* ℂˣ}
    {f F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ)
    (hd : ∀ d : (ZMod N)ˣ, qExpansion 1 (diamondOpCusp k d F) =
      PowerSeries.map σ (qExpansion 1 (diamondOpCusp k d f))) :
    F ∈ cuspFormCharSpace k ((Units.map (σ : ℂ →* ℂ)).comp χ) := by
  rw [mem_cuspFormCharSpace_iff]
  intro d
  have hper := one_mem_strictPeriods_Gamma1_map N
  have hF : qExpansion 1 F = PowerSeries.map σ (qExpansion 1 f) :=
    qExpansion_eq_map_of_diamondOpCusp_eq_map hd
  have hQ : qExpansion 1 (diamondOpCusp k d F) = qExpansion 1 (σ (χ d : ℂ) • F) := by
    simpa only [CuspForm.qExpansion_diamondOpCusp_of_mem_cuspFormCharSpace hf d one_pos hper,
      FunLike.coe_smul, _root_.ModularForm.qExpansion_smul one_pos hper,
      PowerSeries.map_smul_eq_smul_map, hF]
      using hd d
  simp only [diamondOpCuspHom_apply, MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_ofClass]
  exact CuspForm.qExpansion_injective one_pos hper hQ

/-- **A nonzero cusp form determines its nebentypus**: the character spaces of two distinct
characters meet only in `0`, since `⟨d⟩ f = χ(d) • f = χ'(d) • f` forces `χ(d) = χ'(d)`. -/
theorem eq_of_mem_cuspFormCharSpace_of_ne_zero {k : ℤ} {χ χ' : (ZMod N)ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ)
    (hf' : f ∈ cuspFormCharSpace k χ') (h0 : f ≠ 0) : χ = χ' :=
  MonoidHom.ext fun d ↦ Units.ext <| smul_left_injective ℂ h0 <|
    (diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ d hf).symm.trans
      (diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ' d hf')

/-- The modular-form nebentypus character space `M_k(Γ₁(N), χ)`. -/
noncomputable def modFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    Submodule ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  ⨅ d : (ZMod N)ˣ, Module.End.eigenspace (diamondOpHom k d) (↑(χ d))

/-- Defining equation for the sealed `modFormCharSpace`: it is the joint eigenspace of the
diamond operators. -/
lemma modFormCharSpace_def (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    modFormCharSpace k χ =
      ⨅ d : (ZMod N)ˣ, Module.End.eigenspace (diamondOpHom k d) (↑(χ d)) := (rfl)

/-- Membership in `M_k(Γ₁(N), χ)`: `f` is in the `χ`-eigenspace iff `⟨d⟩ f = χ(d) • f`
for every `d ∈ (ZMod N)ˣ`. -/
@[simp]
theorem mem_modFormCharSpace_iff (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) : f ∈ modFormCharSpace k χ ↔
    ∀ d : (ZMod N)ˣ, diamondOpHom k d f = (↑(χ d) : ℂ) • f := by
  simp only [modFormCharSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- Diamond operators act by `χ(d)` on elements of `M_k(Γ₁(N), χ)`. Not `@[simp]`: `χ`
occurs only in the hypothesis and the right-hand side, so `simp` cannot infer it. -/
theorem diamondOp_apply_of_mem_modFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (d : (ZMod N)ˣ) {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k χ) :
    diamondOp k d f = (↑(χ d) : ℂ) • f :=
  (mem_modFormCharSpace_iff k χ f).mp hf d

/-- **A nonzero modular form determines its nebentypus**: the character spaces of two distinct
characters meet only in `0`, since `⟨d⟩ f = χ(d) • f = χ'(d) • f` forces `χ(d) = χ'(d)`. -/
theorem eq_of_mem_modFormCharSpace_of_ne_zero {k : ℤ} {χ χ' : (ZMod N)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ)
    (hf' : f ∈ modFormCharSpace k χ') (h0 : f ≠ 0) : χ = χ' :=
  MonoidHom.ext fun d ↦ Units.ext <| smul_left_injective ℂ h0 <|
    (diamondOp_apply_of_mem_modFormCharSpace k χ d hf).symm.trans
      (diamondOp_apply_of_mem_modFormCharSpace k χ' d hf')

/-- **Bridge**: for a `Gamma1`-invariant modular form `f`, membership in the
diamond-eigenspace `modFormCharSpace k χ₀` is equivalent to the classical nebentypus
relation `f ∣[k] g = χ₀(d_g) • f` for all `g ∈ Γ₀(N)`. -/
theorem mem_modFormCharSpace_iff_nebentypus (k : ℤ) (χ₀ : (ZMod N)ˣ →* ℂˣ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) : f ∈ modFormCharSpace k χ₀ ↔
    ∀ g : ↥(Gamma0 N),
      (⇑f) ∣[k] mapGL ℝ (g : SL(2, ℤ)) = (↑(χ₀ ((Gamma0Map N).toHomUnits g)) : ℂ) • ⇑f := by
  rw [mem_modFormCharSpace_iff]
  refine ⟨fun h g ↦ ?_, fun h d ↦ ?_⟩
  · have hd := h ((Gamma0Map N).toHomUnits g)
    rw [diamondOpHom_apply, diamondOp_eq_diamondOpAux k _ g rfl] at hd
    exact congr_arg (⇑· : ModularForm _ k → _) hd
  · obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
    rw [diamondOpHom_apply, diamondOp_eq_diamondOpAux k d g hg, ← hg]
    exact ModularForm.ext (congr_fun (h g))

/-- **A matrix of `Γ₀(N)` whose lower-right entry is `1` modulo a divisor `M` acts trivially on
`M_k(Γ₁(N), χ)` when `χ` is pulled back from a character modulo `M`**: its nebentypus value is
`χ₀` of the lower-right entry modulo `M`, which is `χ₀ 1 = 1`. -/
theorem slash_mapGL_eq_self_of_comp_of_mem_modFormCharSpace {k : ℤ} {M N : ℕ} (hMN : M ∣ N)
    {χ : (ZMod N)ˣ →* ℂˣ} {χ₀ : (ZMod M)ˣ →* ℂˣ} (hcomp : χ = χ₀.comp (ZMod.unitsMap hMN))
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ)
    {β : SL(2, ℤ)} (hβ : β ∈ Gamma0 N) (hβ11 : ((β 1 1 : ℤ) : ZMod M) = 1) :
    ⇑f ∣[k] mapGL ℝ β = ⇑f := by
  rw [(mem_modFormCharSpace_iff_nebentypus k χ f).mp hf ⟨β, hβ⟩, hcomp, MonoidHom.comp_apply,
    ← Gamma0Map_toHomUnits_of_dvd hMN ⟨β, hβ⟩ (Gamma0_le_Gamma0_of_dvd hMN hβ)]
  have h1 : (Gamma0Map M).toHomUnits ⟨β, Gamma0_le_Gamma0_of_dvd hMN hβ⟩ = 1 := by
    refine Units.ext ?_
    rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply]
    exact hβ11
  rw [h1, map_one, Units.val_one, one_smul]

/-- **Bridge (cusp forms)**: for a `Gamma1`-invariant cusp form `f`, membership in the
diamond-eigenspace `cuspFormCharSpace k χ₀` is equivalent to the classical nebentypus
relation `f ∣[k] g = χ₀(d_g) • f` for all `g ∈ Γ₀(N)`. -/
theorem mem_cuspFormCharSpace_iff_nebentypus (k : ℤ) (χ₀ : (ZMod N)ˣ →* ℂˣ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) : f ∈ cuspFormCharSpace k χ₀ ↔
    ∀ g : ↥(Gamma0 N),
      (⇑f) ∣[k] mapGL ℝ (g : SL(2, ℤ)) = (↑(χ₀ ((Gamma0Map N).toHomUnits g)) : ℂ) • ⇑f := by
  rw [mem_cuspFormCharSpace_iff]
  refine ⟨fun h g ↦ ?_, fun h d ↦ ?_⟩
  · have hd := h ((Gamma0Map N).toHomUnits g)
    rw [diamondOpCuspHom_apply, diamondOpCusp_eq_diamondOpCuspAux k _ g rfl] at hd
    exact congr_arg (⇑· : CuspForm _ k → _) hd
  · obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
    rw [diamondOpCuspHom_apply, diamondOpCusp_eq_diamondOpCuspAux k d g hg, ← hg]
    exact CuspForm.ext (congr_fun (h g))

/-- **Powers of cusp forms with nebentypus.** For `n ≠ 0`, the `n`-th power of a cusp form
`f ∈ S_k(Γ₁(N), χ)` is a cusp form in `S_{n k}(Γ₁(N), χ ^ n)`. -/
theorem exists_mem_cuspFormCharSpace_coe_eq_pow {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) {n : ℕ}
    (hn : n ≠ 0) :
    ∃ g ∈ cuspFormCharSpace (n * k) (χ ^ n), ⇑g = ⇑f ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let g : CuspForm ((Gamma1 N).map (mapGL ℝ)) ((m + 1 : ℕ) * k) :=
    CuspForm.mcast (by push_cast; ring)
      (f.mulModularForm ((CuspForm.toModularFormₗ f).pow m))
  have hg : ⇑g = ⇑f ^ (m + 1) := by
    rw [show ⇑g = ⇑(f.mulModularForm _) from funext (CuspForm.mcast_apply _ _ rfl),
      CuspForm.coe_mulModularForm, ModularForm.coe_pow, pow_succ',
      show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f)]
  refine ⟨g, ?_, hg⟩
  rw [mem_cuspFormCharSpace_iff_nebentypus] at hf ⊢
  intro γ
  rw [hg, ModularForm.pow_slash, hf γ, smul_pow]
  simp

/-- **Powers of modular forms with nebentypus.** The `n`-th power of a modular form
`g ∈ M_l(Γ₁(N), ψ)` lies in `M_{n l}(Γ₁(N), ψ ^ n)`. -/
theorem pow_mem_modFormCharSpace {l : ℤ} {ψ : (ZMod N)ˣ →* ℂˣ}
    {g : ModularForm ((Gamma1 N).map (mapGL ℝ)) l} (hg : g ∈ modFormCharSpace l ψ) (n : ℕ) :
    g.pow n ∈ modFormCharSpace (n * l) (ψ ^ n) := by
  rw [mem_modFormCharSpace_iff_nebentypus] at hg ⊢
  intro γ
  rw [ModularForm.coe_pow, ModularForm.pow_slash, hg γ, smul_pow]
  simp

/-- **The nebentypus of a product of modular forms.** For `f ∈ M_k(Γ₁(N), χ)` and
`g ∈ M_l(Γ₁(N), ψ)`, the product `f g` lies in `M_{k + l}(Γ₁(N), χ ψ)`. -/
theorem mul_mem_modFormCharSpace {k l : ℤ} {χ ψ : (ZMod N)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ)
    {g : ModularForm ((Gamma1 N).map (mapGL ℝ)) l} (hg : g ∈ modFormCharSpace l ψ) :
    f.mul g ∈ modFormCharSpace (k + l) (χ * ψ) := by
  rw [mem_modFormCharSpace_iff_nebentypus] at hf hg ⊢
  intro γ
  rw [ModularForm.coe_mul, ModularForm.mul_slash, hf γ, hg γ, smul_mul_smul_comm]
  simp

/-- **The nebentypus of a product.** For `f ∈ S_k(Γ₁(N), χ)` and `g ∈ M_l(Γ₁(N), ψ)`, the product
`f g` lies in `S_{k + l}(Γ₁(N), χ ψ)`. -/
theorem mulModularForm_mem_cuspFormCharSpace {k l : ℤ} {χ ψ : (ZMod N)ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ)
    {g : ModularForm ((Gamma1 N).map (mapGL ℝ)) l} (hg : g ∈ modFormCharSpace l ψ) :
    f.mulModularForm g ∈ cuspFormCharSpace (k + l) (χ * ψ) := by
  rw [mem_cuspFormCharSpace_iff_nebentypus] at hf ⊢
  rw [mem_modFormCharSpace_iff_nebentypus] at hg
  intro γ
  rw [CuspForm.coe_mulModularForm, ModularForm.mul_slash, hf γ, hg γ, smul_mul_smul_comm]
  simp

/-- **The `χ`-invariant functions for `Γ₀(N)`**: those `f : ℍ → ℂ` with
`f ∣[k] g = χ(d_g) • f` for every `g ∈ Γ₀(N)`.

This is the nebentypus relation of `mem_modFormCharSpace_iff_nebentypus` read on plain functions
rather than on bundled modular forms. Constructions that act on functions before modularity is
known need it in that form: the level-lowering descent (`ModularForms/Degeneracy.lean`), which
reads the relation off `f ∣[k] diag(l, 1)` for a bare function `f`, and the twisted Hecke slash
sums (`ModularForms/HeckeSlash/Nebentypus/`), which are endomorphisms of all of `ℍ → ℂ`. -/
def functionCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | ∀ g : ↥(Gamma0 N),
    f ∣[k] mapGL ℝ (g : SL(2, ℤ)) = (↑(χ ((Gamma0Map N).toHomUnits g)) : ℂ) • f}
  zero_mem' := by simp
  add_mem' := by
    intro f₁ f₂ hf₁ hf₂ g
    rw [SlashAction.add_slash, hf₁ g, hf₂ g, smul_add]
  smul_mem' := by
    intro c f hf g
    rw [ModularForm.smul_slash_of_det_pos k
      (det_pos_of_mem_slGL (MonoidHom.mem_range.mpr ⟨_, rfl⟩)), hf g]
    exact smul_comm c _ f

/-- Membership in `functionCharSpace` is the nebentypus relation, by definition.

The carrier is the right-hand side of `mem_modFormCharSpace_iff_nebentypus` verbatim, and *not* a
joint eigenspace: unlike `modFormCharSpace`, this is not `⨅ d, eigenspace ...`, because the
diamond operators are built from the slash as a bundled endomorphism of `ModularForm` and have no
counterpart on plain functions. `coe_mem_functionCharSpace_iff` and
`coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace` are what tie the notions together. -/
@[simp] lemma mem_functionCharSpace_iff (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) (f : ℍ → ℂ) :
    f ∈ functionCharSpace k χ ↔ ∀ g : ↥(Gamma0 N),
      f ∣[k] mapGL ℝ (g : SL(2, ℤ)) = (↑(χ ((Gamma0Map N).toHomUnits g)) : ℂ) • f := Iff.rfl

/-- A `χ`-invariant function for `Γ₀(N)` is scaled by `χ(d_g)` under the slash by `g ∈ Γ₀(N)`.
Not `@[simp]`: `χ` occurs only in the hypothesis and the right-hand side, so `simp` cannot infer
it. -/
theorem slash_mapGL_eq_smul_of_mem_functionCharSpace {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ} {f : ℍ → ℂ}
    (hf : f ∈ functionCharSpace k χ) (g : ↥(Gamma0 N)) :
    f ∣[k] mapGL ℝ (g : SL(2, ℤ)) = (↑(χ ((Gamma0Map N).toHomUnits g)) : ℂ) • f :=
  (mem_functionCharSpace_iff k χ f).mp hf g

/-- A `χ`-invariant function for `Γ₀(N)` is invariant under `Γ₁(N)`, on which `χ(d_g)` is `1`. -/
lemma slash_mapGL_eq_self_of_mem_functionCharSpace_of_mem_Gamma1 {k : ℤ}
    {χ : (ZMod N)ˣ →* ℂˣ} {f : ℍ → ℂ} (hf : f ∈ functionCharSpace k χ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 N) : f ∣[k] mapGL ℝ γ = f := by
  have h := slash_mapGL_eq_smul_of_mem_functionCharSpace hf ⟨γ, Gamma1_le_Gamma0 N hγ⟩
  rwa [(mem_Gamma1_iff_toHomUnits_eq_one _).mp hγ, map_one, Units.val_one, one_smul] at h

/-- A `χ`-invariant function for `Γ₀(N)` is invariant under the image of `Γ₁(N)` in `GL(2, ℝ)`,
the form of invariance that `ModularForm.ofSlashInvariant` takes. -/
lemma slash_eq_self_of_mem_functionCharSpace {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ} {f : ℍ → ℂ}
    (hf : f ∈ functionCharSpace k χ) : ∀ γ ∈ (Gamma1 N).map (mapGL ℝ), f ∣[k] γ = f := by
  intro _ hγ
  obtain ⟨γ, hγN, rfl⟩ := Subgroup.mem_map.mp hγ
  exact slash_mapGL_eq_self_of_mem_functionCharSpace_of_mem_Gamma1 hf hγN

/-- A `χ`-invariant function for `Γ₀(N)` has the same slash by two matrices of `SL(2, ℤ)` whose
lower rows agree modulo `N`, since these lie in one right coset of `Γ₁(N)`
(`CongruenceSubgroup.mul_inv_mem_Gamma1_iff_dvd_sub`). -/
lemma slash_mapGL_eq_of_mem_functionCharSpace_of_dvd_sub {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    {f : ℍ → ℂ} (hf : f ∈ functionCharSpace k χ) {A B : SL(2, ℤ)}
    (h10 : (N : ℤ) ∣ A 1 0 - B 1 0) (h11 : (N : ℤ) ∣ A 1 1 - B 1 1) :
    f ∣[k] mapGL ℝ A = f ∣[k] mapGL ℝ B := by
  conv_lhs => rw [← inv_mul_cancel_right A B]
  rw [map_mul, SlashAction.slash_mul, slash_mapGL_eq_self_of_mem_functionCharSpace_of_mem_Gamma1 hf
    (mul_inv_mem_Gamma1_iff_dvd_sub.mpr ⟨h10, h11⟩)]

/-- **Bridge to the modular-form character space**: a modular form lies in `modFormCharSpace k χ`
exactly when its underlying function is `χ`-invariant. Both sides are the same relation; this
records that `functionCharSpace` is not a second notion. -/
lemma coe_mem_functionCharSpace_iff (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (⇑f) ∈ functionCharSpace k χ ↔ f ∈ modFormCharSpace k χ :=
  (mem_modFormCharSpace_iff_nebentypus k χ f).symm

/-- **Bridge to the cusp-form character space**: a cusp form lies in `cuspFormCharSpace k χ`
exactly when its underlying function is `χ`-invariant; the cusp-form counterpart of
`coe_mem_functionCharSpace_iff`. -/
lemma coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (⇑f) ∈ functionCharSpace k χ ↔ f ∈ cuspFormCharSpace k χ :=
  (mem_cuspFormCharSpace_iff_nebentypus k χ f).symm

/-- The diamond operator indexed by a natural number: `⟨n⟩` is `diamondOp` at the unit `n mod N`
when `n` is coprime to `N`, and `0` otherwise.

This is `⟨n⟩` as Diamond–Shurman §5.3 writes it. Extending the index from `(ZMod N)ˣ` to `ℕ` by
zero is what lets the Hecke recurrence at a prime power be stated uniformly: the `⟨p⟩` term
simply vanishes when `p ∣ N`, instead of the recurrence needing a separate case.

Follows `diamondOp_n` of the AINTLIB `LeanModularForms` project
(`HeckeRIngs/GL2/HeckeT_n.lean`, <https://github.com/CBirkbeck/AINTLIB>, commit
`ce76186b5f61c846d770d2f87eb76ba5b9c9117a`, Apache-2.0). -/
-- The statement is that project's; the proofs below are re-derived against the current Mathlib
-- pin, where `dif_pos`/`dif_neg` are deprecated and the coprime lemma cannot carry `@[simp]`.
noncomputable def diamondOpNat (k : ℤ) (n : ℕ) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] ModularForm ((Gamma1 N).map (mapGL ℝ)) k :=
  if h : Nat.Coprime n N then diamondOp k (ZMod.unitOfCoprime n h) else 0

/-- When `n` is coprime to `N`, `⟨n⟩` is the diamond operator at the unit `n mod N`. -/
-- Not a `simp` lemma: the right-hand side mentions the coprimality proof `h`, which `simp`
-- cannot recover from the left-hand side, so it could never apply. Its negative counterpart is
-- `simp`-able because that right-hand side is just `0`.
lemma diamondOpNat_of_coprime (k : ℤ) {n : ℕ} (h : Nat.Coprime n N) :
    diamondOpNat k n = diamondOp k (ZMod.unitOfCoprime n h) :=
  dite_eq_left_of_eq_true (by simpa using h)

/-- When `n` is not coprime to `N`, `⟨n⟩` vanishes. This is the case that lets the prime-power
Hecke recurrence be stated without splitting on whether `p` divides the level. -/
@[simp]
lemma diamondOpNat_of_not_coprime (k : ℤ) {n : ℕ} (h : ¬ Nat.Coprime n N) :
    diamondOpNat (N := N) k n = 0 :=
  dite_eq_right_of_eq_false (by simpa using h)

/-- The cusp-form diamond operator indexed by a natural number: `⟨n⟩` is `diamondOpCusp` at the
unit `n mod N` when `n` is coprime to `N`, and `0` otherwise — the cusp-form counterpart of
`diamondOpNat`, and the reason the prime Hecke operator on `S_k(Γ₁(N))` has one formula at every
prime rather than one per divisibility case. -/
noncomputable def diamondOpCuspNat (k : ℤ) (n : ℕ) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  if h : Nat.Coprime n N then diamondOpCusp k (ZMod.unitOfCoprime n h) else 0

/-- When `n` is coprime to `N`, `⟨n⟩` is the cusp diamond operator at the unit `n mod N`. -/
-- Not a `simp` lemma, for the reason given at `diamondOpNat_of_coprime`.
lemma diamondOpCuspNat_of_coprime (k : ℤ) {n : ℕ} (h : Nat.Coprime n N) :
    diamondOpCuspNat k n = diamondOpCusp k (ZMod.unitOfCoprime n h) :=
  dite_eq_left_of_eq_true (by simpa using h)

/-- When `n` is not coprime to `N`, `⟨n⟩` vanishes on cusp forms. -/
@[simp]
lemma diamondOpCuspNat_of_not_coprime (k : ℤ) {n : ℕ} (h : ¬ Nat.Coprime n N) :
    diamondOpCuspNat (N := N) k n = 0 :=
  dite_eq_right_of_eq_false (by simpa using h)

/-- Natural-number diamond operators act by `χ(n)` when `n` is coprime to `N` and vanish
otherwise on elements of `M_k(Γ₁(N), χ)`. Not `@[simp]`: `χ` occurs only in the hypothesis and
the right-hand side, so `simp` cannot infer it. -/
theorem diamondOpNat_apply_of_mem_modFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) (n : ℕ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    diamondOpNat k n f =
      if h : Nat.Coprime n N then (↑(χ (ZMod.unitOfCoprime n h)) : ℂ) • f else 0 := by
  split_ifs with h
  · rw [diamondOpNat_of_coprime k h, diamondOp_apply_of_mem_modFormCharSpace k χ _ hf]
  · rw [diamondOpNat_of_not_coprime k h, LinearMap.zero_apply]

/-- Natural-number diamond operators act by `χ(n)` when `n` is coprime to `N` and vanish
otherwise on elements of `S_k(Γ₁(N), χ)`. Not `@[simp]`: `χ` occurs only in the hypothesis and
the right-hand side, so `simp` cannot infer it. -/
theorem diamondOpCuspNat_apply_of_mem_cuspFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) (n : ℕ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    diamondOpCuspNat k n f =
      if h : Nat.Coprime n N then (↑(χ (ZMod.unitOfCoprime n h)) : ℂ) • f else 0 := by
  split_ifs with h
  · rw [diamondOpCuspNat_of_coprime k h, diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ _ hf]
  · rw [diamondOpCuspNat_of_not_coprime k h, LinearMap.zero_apply]

/-- Slashing by a `Γ₀(N)` representative with lower-right unit `n` is the zero-extended
diamond operator `⟨n⟩` on modular forms. -/
theorem slash_mapGL_eq_diamondOpNat {n : ℕ} (k : ℤ) (h : Nat.Coprime n N)
    (g : ↥(Gamma0 N)) (hg : (Gamma0Map N).toHomUnits g = ZMod.unitOfCoprime n h)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑f ∣[k] (mapGL ℚ (g : SL(2, ℤ)) : GL (Fin 2) ℚ) = ⇑(diamondOpNat k n f) := by
  rw [ModularForm.rat_slash_mapGL, diamondOpNat_of_coprime k h, coe_diamondOp k _ g hg f]

/-- The cusp-form counterpart of `slash_mapGL_eq_diamondOpNat`. -/
theorem slash_mapGL_eq_diamondOpCuspNat {n : ℕ} (k : ℤ) (h : Nat.Coprime n N)
    (g : ↥(Gamma0 N)) (hg : (Gamma0Map N).toHomUnits g = ZMod.unitOfCoprime n h)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑f ∣[k] (mapGL ℚ (g : SL(2, ℤ)) : GL (Fin 2) ℚ) = ⇑(diamondOpCuspNat k n f) := by
  rw [ModularForm.rat_slash_mapGL, diamondOpCuspNat_of_coprime k h,
    coe_diamondOpCusp k _ g hg f]

/-- **Slashing by the Bézout twist is the diamond operator `⟨p⟩`.** The twist is the `Γ₀(N)`
element of lower-right entry `p`, so this is `coe_diamondOp` at that representative, transported
across the `ℚ`/`ℝ` bridge. -/
theorem slash_mapGL_gamma0Twist_eq_diamondOpNat {p : ℕ} (k : ℤ) (h : Nat.Coprime p N)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑f ∣[k] (mapGL ℚ (gamma0Twist N p h) : GL (Fin 2) ℚ) = ⇑(diamondOpNat k p f) :=
  slash_mapGL_eq_diamondOpNat k h ⟨gamma0Twist N p h, gamma0Twist_mem_Gamma0 h⟩
    (Gamma0Map_toHomUnits_gamma0Twist h) f

/-- **Slashing by the Bézout twist is the diamond operator `⟨p⟩`**, on cusp forms. -/
theorem slash_mapGL_gamma0Twist_eq_diamondOpCuspNat {p : ℕ} (k : ℤ) (h : Nat.Coprime p N)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑f ∣[k] (mapGL ℚ (gamma0Twist N p h) : GL (Fin 2) ℚ) = ⇑(diamondOpCuspNat k p f) :=
  slash_mapGL_eq_diamondOpCuspNat k h ⟨gamma0Twist N p h, gamma0Twist_mem_Gamma0 h⟩
    (Gamma0Map_toHomUnits_gamma0Twist h) f

/-! ### The character spaces under the cusp-form coercion -/

/-- The diamond operator commutes with the coercion `S_k(Γ) → M_k(Γ)`: `⟨d⟩` slashes by a
representative of `d`, which does not see whether a form vanishes at the cusps. -/
@[simp]
theorem diamondOp_coe_cuspForm (k : ℤ) (d : (ZMod N)ˣ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    diamondOp k d (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      (diamondOpCusp k d f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
  refine DFunLike.coe_injective ?_
  rw [coe_diamondOp k d g hg, ModularFormClass.coe_modularForm,
    ModularFormClass.coe_modularForm, coe_diamondOpCusp k d g hg]

/-- The natural-number diamond operators commute with the coercion `S_k(Γ) → M_k(Γ)`. -/
@[simp]
theorem diamondOpNat_coe_cuspForm (k : ℤ) (n : ℕ) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    diamondOpNat k n (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      (diamondOpCuspNat k n f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  by_cases h : n.Coprime N
  · rw [diamondOpNat_of_coprime k h, diamondOpCuspNat_of_coprime k h, diamondOp_coe_cuspForm]
  · rw [diamondOpNat_of_not_coprime k h, diamondOpCuspNat_of_not_coprime k h,
      LinearMap.zero_apply, LinearMap.zero_apply, ← CuspForm.toModularFormₗ_eq_coe, map_zero]

/-- **A cusp form is a `χ`-form exactly when the modular form underlying it is.** Membership in
either character space is the same family of diamond eigenvalue equations, and the coercion is
pointwise, so the two conditions transport across it.

Not `@[simp]`: the left-hand side is itself simp-reducible — `mem_modFormCharSpace_iff` is
`@[simp]` and rewrites it to the diamond eigenvalue equations — so this lemma could never fire
as a rewrite rule, and tagging it makes the `simpNF` linter fail. Use it explicitly, as
`Parity.lean` does. -/
theorem coe_mem_modFormCharSpace_iff (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) ∈ modFormCharSpace k χ ↔
      f ∈ cuspFormCharSpace k χ := by
  simp only [mem_modFormCharSpace_iff, mem_cuspFormCharSpace_iff, diamondOpHom_apply,
    diamondOpCuspHom_apply, diamondOp_coe_cuspForm]
  exact forall_congr' fun d ↦
    ⟨fun h ↦ DFunLike.ext _ _ fun τ ↦ DFunLike.congr_fun h τ,
      fun h ↦ DFunLike.ext _ _ fun τ ↦ DFunLike.congr_fun h τ⟩

/-- **A matrix of `Γ₀(N)` whose lower-right entry is `1` modulo a divisor `M` acts trivially on
`S_k(Γ₁(N), χ)` when `χ` is pulled back from a character modulo `M`**: its nebentypus value is
`χ₀` of the lower-right entry modulo `M`, which is `χ₀ 1 = 1`. -/
theorem slash_mapGL_eq_self_of_comp_of_mem_cuspFormCharSpace {k : ℤ} {M N : ℕ} (hMN : M ∣ N)
    {χ : (ZMod N)ˣ →* ℂˣ} {χ₀ : (ZMod M)ˣ →* ℂˣ} (hcomp : χ = χ₀.comp (ZMod.unitsMap hMN))
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) {β : SL(2, ℤ)}
    (hβ : β ∈ Gamma0 N) (hβ11 : ((β 1 1 : ℤ) : ZMod M) = 1) : ⇑f ∣[k] mapGL ℝ β = ⇑f :=
  slash_mapGL_eq_self_of_comp_of_mem_modFormCharSpace hMN hcomp
    ((coe_mem_modFormCharSpace_iff k χ f).mpr hf) hβ hβ11

/-- **The inclusion of character spaces along `S_k(Γ₁(N)) → M_k(Γ₁(N))`.** A cusp form lies in
`S_k(N, χ)` exactly when the modular form underlying it lies in `M_k(N, χ)`
(`coe_mem_modFormCharSpace_iff`), so Mathlib's `CuspForm.toModularFormₗ` restricts to a map
between the character spaces. This is the map along which a statement about `modFormCharSpace`
specialises to `cuspFormCharSpace`. -/
noncomputable def cuspToModFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    cuspFormCharSpace k χ →ₗ[ℂ] modFormCharSpace k χ :=
  LinearMap.codRestrict (modFormCharSpace k χ)
    (CuspForm.toModularFormₗ.comp (cuspFormCharSpace k χ).subtype)
    fun f ↦ (coe_mem_modFormCharSpace_iff k χ _).mpr f.property

@[simp]
theorem coe_cuspToModFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) (f : cuspFormCharSpace k χ) :
    (cuspToModFormCharSpace k χ f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      ((f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := (rfl)

/-- The inclusion of character spaces is injective: it restricts Mathlib's injective
`CuspForm.toModularFormₗ`. -/
theorem cuspToModFormCharSpace_injective (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    Function.Injective (cuspToModFormCharSpace k χ) := fun _ _ h ↦
  Subtype.ext (CuspForm.toModularFormₗ_injective (congrArg Subtype.val h))

/-- The image of `S_k(N, χ)` in `M_k(N, χ)` consists of the forms of nebentypus `χ` that are cusp
forms. -/
theorem mem_range_cuspToModFormCharSpace_iff (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (f : modFormCharSpace k χ) :
    f ∈ LinearMap.range (cuspToModFormCharSpace k χ) ↔
      (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) ∈
        ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) k := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [coe_cuspToModFormCharSpace]
    exact ModularForm.CuspForm.isCuspForm_toModularFormₗ (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
  · rintro ⟨g, hg⟩
    have hgmem : (g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) ∈ modFormCharSpace k χ := by
      rw [← CuspForm.toModularFormₗ_eq_coe, hg]
      exact f.property
    exact ⟨⟨g, (coe_mem_modFormCharSpace_iff k χ g).mp hgmem⟩, Subtype.ext hg⟩

/-- The projection onto a diamond-stable complement of the cusp forms in `M_k(Γ₁(N))` commutes
with the diamond operator, which also preserves the cusp forms. -/
theorem commute_projection_diamondOp {k : ℤ} {d : (ZMod N)ˣ}
    {F : Submodule ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k)}
    (hF : IsCompl F (ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) k))
    (hd : ∀ f ∈ F, diamondOp k d f ∈ F) :
    Commute (F.projection _ hF) (diamondOp k d) := by
  apply (LinearMap.IsIdempotentElem.commute_iff (Submodule.isIdempotentElem_projection _)).mpr
  rw [Submodule.range_projection, Submodule.ker_projection]
  constructor
  · exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mpr hd
  · apply (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mpr
    rintro f ⟨s, rfl⟩
    rw [CuspForm.toModularFormₗ_eq_coe, diamondOp_coe_cuspForm]
    exact ModularForm.CuspForm.isCuspForm_toModularFormₗ _

/-- The projection onto a diamond-stable complement of the cusp forms in `M_k(Γ₁(N))` preserves
each nebentypus space `M_k(N, χ)`. -/
theorem projection_mem_modFormCharSpace {k : ℤ}
    {F : Submodule ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k)}
    (hF : IsCompl F (ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) k))
    (hd : ∀ d : (ZMod N)ˣ, ∀ f ∈ F, diamondOp k d f ∈ F) (χ : (ZMod N)ˣ →* ℂˣ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    F.projection _ hF f ∈ modFormCharSpace k χ := by
  rw [mem_modFormCharSpace_iff]
  intro d
  rw [diamondOpHom_apply, ← (commute_projection_diamondOp hF (hd d)).apply_apply,
    diamondOp_apply_of_mem_modFormCharSpace k χ d hf, map_smul]

/-- **A diamond-stable complement of the cusp forms splits each nebentypus space.** If `F` is a
complement of the cusp forms in `M_k(Γ₁(N))` stable under the diamond operators, then its forms of
nebentypus `χ` form a complement of the image of `S_k(N, χ)` in `M_k(N, χ)`. -/
theorem isCompl_comap_subtype_range_cuspToModFormCharSpace {k : ℤ}
    {F : Submodule ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k)}
    (hF : IsCompl F (ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) k))
    (hd : ∀ d : (ZMod N)ˣ, ∀ f ∈ F, diamondOp k d f ∈ F) (χ : (ZMod N)ˣ →* ℂˣ) :
    IsCompl (F.comap (modFormCharSpace k χ).subtype)
      (LinearMap.range (cuspToModFormCharSpace k χ)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro f hfF hfS
    exact Subtype.ext (Submodule.disjoint_def.mp hF.disjoint _ hfF
      ((mem_range_cuspToModFormCharSpace_iff k χ f).mp hfS))
  · refine codisjoint_iff.mpr (eq_top_iff.mpr fun f _ ↦ ?_)
    let e : modFormCharSpace k χ :=
      ⟨F.projection _ hF f, projection_mem_modFormCharSpace hF hd χ f.property⟩
    have he : e ∈ F.comap (modFormCharSpace k χ).subtype := by
      rw [Submodule.mem_comap, Submodule.subtype_apply]
      exact Submodule.projection_apply_mem _ _
    have hs : f - e ∈ LinearMap.range (cuspToModFormCharSpace k χ) :=
      (mem_range_cuspToModFormCharSpace_iff k χ _).mpr (Submodule.sub_projection_mem _ _)
    exact Submodule.mem_sup.mpr ⟨e, he, f - e, hs, add_sub_cancel _ _⟩

end TauCeti
