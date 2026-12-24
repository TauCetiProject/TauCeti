/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.GluedTensor
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
public import TauCeti.RepresentationTheory.Coinduced.KernelLift.Chain

/-!
# Chain data

Let `W` be Weil data for a CM field `E` containing a primitive fourth and a primitive seventh root
of unity, let `X : ℕ → Type*` be a chain of finite index types with sign vectors `σ_j` on `X_j`,
and give `Hom(X_j, X_{j+1})` the signs `(k, l) ↦ σ_{j+1}(k) σ_j(l)`
(`TauCeti.WeilData.chainSigns`). For automorphic characters `a_j`, `b_j` of `U(1)` and finite
points `g_j` of `U(X_j)`, write `ω_j(g_j, g_{j+1})` for the Weil representation `ω_{a_j,b_j}` of
the pair `U(X_j) × U(X_{j+1})` on `𝒮(Hom(X_j, X_{j+1}))` (`TauCeti.WeilData.chainWeilOp`), and
`⨂_i ω_{2i}(g_{2i}, g_{2i+1}) ⊗ ω_{2i+1}(g_{2i+1}, g_{2i+2})` for its action on the tensor space
of data of `p` double lifts (`TauCeti.WeilData.chainTensorWeilOp`).

For levels `K_j`, a tensor `w` is *jointly invariant* if it is fixed by this action for every
`(g_j)` with `g_j ∈ K_j` and `g_{2p} = 1` (`TauCeti.WeilData.ChainTensor.IsInvariant`). A chain
datum (`TauCeti.WeilData.IsChainDatum`) is a coefficient function `Ψ` on translations with
admissible and supported support, values in a subring `R` of `ℂ` (the numbers integral away from a
level), conjugates of summed size at most `B` when a condition `Q` holds, and jointly invariant
glued tensor. A weak chain datum (`TauCeti.WeilData.IsWeakChainDatum`) drops the support condition
and asks the family `(Ψ(y) • id, (v_j(y))_j)` to be jointly invariant for kernels `k_j` in the
sense of `Representation.CoindKernel.IsJointlyInvariant`.

## Main definitions

* `TauCeti.WeilData.chainWeilOp`, `TauCeti.WeilData.chainTensorWeilOp`: the actions.
* `TauCeti.WeilData.ChainTensor.IsInvariant`: joint invariance of a tensor of data.
* `TauCeti.WeilData.IsChainDatum`, `TauCeti.WeilData.IsWeakChainDatum`: (weak) chain data.

## Main results

* `TauCeti.WeilData.ChainTensor.IsInvariant.add`, `TauCeti.WeilData.ChainTensor.IsInvariant.smul`,
  `TauCeti.WeilData.ChainTensor.isInvariant_zero`: the jointly invariant tensors form a subspace.
* `TauCeti.WeilData.ChainTensor.isInvariant_of_forall_eq_bot`: for trivial levels every tensor is
  jointly invariant.
* `TauCeti.WeilData.IsChainDatum.add`: the sum of chain data with bounds `B₁`, `B₂` is a chain
  datum with bound `B₁ + B₂`; `TauCeti.WeilData.isChainDatum_zero`,
  `TauCeti.WeilData.IsChainDatum.mono`.
* `TauCeti.WeilData.ChainTensor.isInvariant_plainVacuum_zero`: at the trivial characters and
  integral levels, the plain vacuum of the zero translation is jointly invariant.
* `TauCeti.WeilData.gluedVacuum_empty`, `TauCeti.WeilData.isChainDatum_single_zero`: with no
  places to glue at, the coefficient `1` at the zero translation is a chain datum.
* `TauCeti.WeilData.isWeakChainDatum_zero`, `TauCeti.WeilData.IsWeakChainDatum.mono`.
* `TauCeti.WeilData.IsWeakChainDatum.sum_compUpTo_eq_finsum`: at free levels, the combination of
  the chains of a weak chain datum is a plain sum over tuples of double-coset classes.

## Provenance

Adapted from `New.Data.ChainTensor.IsInvariant`, `New.Data.IsChainDatum` and
`New.Data.IsWeakChainDatum` in `src/New/UpperBound/Objects/Columns.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the levels, the characters, the twist `ϑ`, the
places dividing `q_ϑ` and `M q_ϑ`, the ring of numbers integral away from `q_ϑ` and the bounds
`M^{3fmn_m²}` and `exp(x^60)` are fixed by the datum; here they are parameters, the condition
`Q(ϑ) = ∅` is a proposition `Q`, and the kernels and data of a weak chain datum are any kernels of
smooth coinduced representations with any data `v_j`.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti

namespace WeilData

open adelicUnitaryGroup

section Invariant

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {X : ℕ → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] (σ : ∀ j, X j → ℤˣ)
  (a b : ℕ → normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The signs `(k, l) ↦ σ_{j+1}(k) σ_j(l)` of `Hom(X_j, X_{j+1})` for sign vectors `σ_j` on the
`X_j`. -/
abbrev chainSigns (j : ℕ) : X (j + 1) × X j → ℤˣ :=
  pairSigns (σ (j + 1)) (σ j)

/-- The operator `ω_j(g_j, g_{j+1})` on `𝒮(Hom(X_j, X_{j+1}))`: the Weil representation
`ω_{a_j,b_j}` of the pair `U(X_j) × U(X_{j+1})` at the finite points `(1, g_j)`, `(1, g_{j+1})`. -/
noncomputable def chainWeilOp (g : ∀ j, finiteAdelicUnitaryGroup E (X j)) (j : ℕ) :
    Module.End ℂ (W.spaceOfData (chainSigns σ j)) :=
  W.pairWeilRep (σ j) (σ (j + 1)) (a j) (b j) h₄ h₇
    (ofFinite E (σ j) (g j), ofFinite E (σ (j + 1)) (g (j + 1)))

/-- At the trivial finite points, `ω_j(1, 1)` is the identity. -/
@[simp]
theorem chainWeilOp_one (j : ℕ) : W.chainWeilOp σ a b h₄ h₇ 1 j = 1 := by
  rw [chainWeilOp, Pi.one_apply, Pi.one_apply, map_one, map_one, Prod.mk_one_one, map_one]

/-- The action `⨂_i ω_{2i}(g_{2i}, g_{2i+1}) ⊗ ω_{2i+1}(g_{2i+1}, g_{2i+2})` of the finite points
`(g_j)` on the tensor space of data of `p` double lifts. -/
noncomputable def chainTensorWeilOp (g : ∀ j, finiteAdelicUnitaryGroup E (X j)) (p : ℕ) :
    Module.End ℂ (W.ChainTensor (chainSigns σ) p) :=
  PiTensorProduct.map fun i : Fin p ↦ TensorProduct.map
    (W.chainWeilOp σ a b h₄ h₇ g (2 * i)) (W.chainWeilOp σ a b h₄ h₇ g (2 * i + 1))

/-- On a pure tensor, the action of `(g_j)` acts by `ω_{2i} ⊗ ω_{2i+1}` on each double lift. -/
@[simp]
theorem chainTensorWeilOp_tprod (g : ∀ j, finiteAdelicUnitaryGroup E (X j)) (p : ℕ)
    (f : ∀ i : Fin p, W.spaceOfData (chainSigns σ (2 * i)) ⊗[ℂ]
      W.spaceOfData (chainSigns σ (2 * i + 1))) :
    W.chainTensorWeilOp σ a b h₄ h₇ g p (PiTensorProduct.tprod ℂ f) =
      PiTensorProduct.tprod ℂ fun i : Fin p ↦ TensorProduct.map
        (W.chainWeilOp σ a b h₄ h₇ g (2 * i)) (W.chainWeilOp σ a b h₄ h₇ g (2 * i + 1)) (f i) :=
  PiTensorProduct.map_tprod _ f

/-- At the trivial finite points the action on the tensor space of data is the identity. -/
@[simp]
theorem chainTensorWeilOp_one (p : ℕ) : W.chainTensorWeilOp σ a b h₄ h₇ 1 p = 1 := by
  simp only [chainTensorWeilOp, chainWeilOp_one, Module.End.one_eq_id, TensorProduct.map_id,
    PiTensorProduct.map_id]

/-- A tensor `w` of data for `p` double lifts is **jointly invariant** for the levels `K_j` if it
is fixed by `⨂_i ω_{2i}(g_{2i}, g_{2i+1}) ⊗ ω_{2i+1}(g_{2i+1}, g_{2i+2})` for every `(g_j)` with
`g_j ∈ K_j` and `g_{2p} = 1`. -/
def ChainTensor.IsInvariant (K : ∀ j, Subgroup (finiteAdelicUnitaryGroup E (X j))) (p : ℕ)
    (w : W.ChainTensor (chainSigns σ) p) : Prop :=
  ∀ g : ∀ j, finiteAdelicUnitaryGroup E (X j), (∀ j, g j ∈ K j) → g (2 * p) = 1 →
    W.chainTensorWeilOp σ a b h₄ h₇ g p w = w

/-- At the trivial characters, `ω_j(g_j, g_{j+1})` fixes the integral vacuum of every scale when
`g_j` and `g_{j+1}` are integral points. -/
theorem chainWeilOp_one_one_integralVacuum (c : ℂ) {g : ∀ j, finiteAdelicUnitaryGroup E (X j)}
    {j : ℕ} (hg : g j ∈ integralAdelicUnitaryGroup E (X j))
    (hg' : g (j + 1) ∈ integralAdelicUnitaryGroup E (X (j + 1))) :
    W.chainWeilOp σ 1 1 h₄ h₇ g j (W.integralVacuum c (chainSigns σ j)) =
      W.integralVacuum c (chainSigns σ j) := by
  simp only [chainWeilOp, pairWeilRep_apply, Pi.one_apply, pairCharacter_one]
  rw [← ofFinite_finitePart_onHom_ofFinite, integralVacuum_def, map_smul,
    W.dataWeilRep_ofFinite_dataVacuum_eq_self_of_mem_integralAdelicUnitaryGroup h₄ h₇
      (finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup hg hg')]
  simp

variable {W σ a b h₄ h₇} {K : ∀ j, Subgroup (finiteAdelicUnitaryGroup E (X j))} {p : ℕ}
  {w w' : W.ChainTensor (chainSigns σ) p}

/-- Unfolding joint invariance. -/
theorem ChainTensor.isInvariant_iff :
    ChainTensor.IsInvariant W σ a b h₄ h₇ K p w ↔
      ∀ g : ∀ j, finiteAdelicUnitaryGroup E (X j), (∀ j, g j ∈ K j) → g (2 * p) = 1 →
        W.chainTensorWeilOp σ a b h₄ h₇ g p w = w :=
  Iff.rfl

/-- The zero tensor is jointly invariant. -/
theorem ChainTensor.isInvariant_zero : ChainTensor.IsInvariant W σ a b h₄ h₇ K p 0 :=
  fun _ _ _ ↦ map_zero _

/-- A sum of jointly invariant tensors is jointly invariant. -/
theorem ChainTensor.IsInvariant.add (hw : ChainTensor.IsInvariant W σ a b h₄ h₇ K p w)
    (hw' : ChainTensor.IsInvariant W σ a b h₄ h₇ K p w') :
    ChainTensor.IsInvariant W σ a b h₄ h₇ K p (w + w') := fun g hg hg' ↦ by
  rw [map_add, hw g hg hg', hw' g hg hg']

/-- A multiple of a jointly invariant tensor is jointly invariant. -/
theorem ChainTensor.IsInvariant.smul (hw : ChainTensor.IsInvariant W σ a b h₄ h₇ K p w) (r : ℂ) :
    ChainTensor.IsInvariant W σ a b h₄ h₇ K p (r • w) := fun g hg hg' ↦ by
  rw [map_smul, hw g hg hg']

/-- For trivial levels `K_j = ⊥`, every tensor is jointly invariant. -/
theorem ChainTensor.isInvariant_of_forall_eq_bot (hK : ∀ j, K j = ⊥) :
    ChainTensor.IsInvariant W σ a b h₄ h₇ K p w := fun g hg _ ↦ by
  obtain rfl : g = 1 := funext fun j ↦ by simpa [hK j] using hg j
  rw [chainTensorWeilOp_one, one_apply_eq_self]

/-- **The plain vacuum of the zero translation is jointly invariant**: at the trivial characters
and for levels `K_j` inside the integral points, `⨂_i (vac°_{2i} ⊗ vac°_{2i+1})` is jointly
invariant. -/
theorem ChainTensor.isInvariant_plainVacuum_zero
    (hK : ∀ j, K j ≤ integralAdelicUnitaryGroup E (X j)) (c : ℂ) :
    ChainTensor.IsInvariant W σ 1 1 h₄ h₇ K p (W.plainVacuum c (chainSigns σ) p 0) :=
  fun g hg _ ↦ by
    have h (j : ℕ) :=
      W.chainWeilOp_one_one_integralVacuum σ h₄ h₇ c (hK j (hg j)) (hK (j + 1) (hg (j + 1)))
    simp only [plainVacuum_zero, chainTensorWeilOp_tprod, TensorProduct.map_tmul, h]

end Invariant

section SumNorm

variable {E : Type*} [Field E] [NumberField E] {X : ℕ → Type*}

/-- The sum of the sizes `‖τ (Ψ₁ x + Ψ₂ x)‖` over the support of `Ψ₁ + Ψ₂` is at most the sum of
the sums over the supports of `Ψ₁` and `Ψ₂`. -/
private theorem sum_norm_add_le (τ : ℂ ≃+* ℂ) (Ψ₁ Ψ₂ : ChainTranslation E X →₀ ℂ) :
    ∑ x ∈ (Ψ₁ + Ψ₂).support, ‖τ ((Ψ₁ + Ψ₂) x)‖ ≤
      ∑ x ∈ Ψ₁.support, ‖τ (Ψ₁ x)‖ + ∑ x ∈ Ψ₂.support, ‖τ (Ψ₂ x)‖ := by
  classical
  have hz (Ψ : ChainTranslation E X →₀ ℂ) (x : ChainTranslation E X) (hx : x ∉ Ψ.support) :
      ‖τ (Ψ x)‖ = 0 := by
    rw [Finsupp.notMem_support_iff.1 hx, map_zero, norm_zero]
  calc ∑ x ∈ (Ψ₁ + Ψ₂).support, ‖τ ((Ψ₁ + Ψ₂) x)‖
      ≤ ∑ x ∈ Ψ₁.support ∪ Ψ₂.support, ‖τ ((Ψ₁ + Ψ₂) x)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_add fun _ _ _ ↦ norm_nonneg _
    _ ≤ ∑ x ∈ Ψ₁.support ∪ Ψ₂.support, (‖τ (Ψ₁ x)‖ + ‖τ (Ψ₂ x)‖) :=
        Finset.sum_le_sum fun x _ ↦ by rw [add_apply, map_add]; exact norm_add_le _ _
    _ = _ := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun x _ ↦ hz Ψ₁ x,
          ← Finset.sum_subset Finset.subset_union_right fun x _ ↦ hz Ψ₂ x]

end SumNorm

section ChainDatum

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {X : ℕ → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] (σ : ∀ j, X j → ℤˣ)
  (a b : ℕ → normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) [NeZero N]

/-- `Ψ` is a **chain datum** for `p` double lifts, the gluing data `P`, `N`, `c`, `last`, the
levels `K_j`, the admissibility data `α`, `S`, the support `S′`, the subring `R` of `ℂ`, the
condition `Q` and the bound `B` if every translation in its support is admissible for `α` and `S`
and supported on `S′`, its values lie in `R`, `∑_x ‖τ (Ψ x)‖ ≤ B` for every automorphism `τ` of
`ℂ` when `Q` holds, and its glued tensor is jointly invariant for the levels `K_j`. -/
structure IsChainDatum (c : ℂ) (last : ∀ i, X (2 * i)) (p : ℕ)
    (K : ∀ j, Subgroup (finiteAdelicUnitaryGroup E (X j))) (α : 𝔸ᶠ[E])
    (S S' : Set (HeightOneSpectrum (𝓞 E))) (R : Subring ℂ) (Q : Prop) (B : ℝ)
    (Ψ : ChainTranslation E X →₀ ℂ) : Prop where
  /-- Every translation in the support is admissible for `α` and `S`. -/
  isAdmissible : ∀ x ∈ Ψ.support, ChainTranslation.IsAdmissible α S x
  /-- Every translation in the support is supported on `S′`. -/
  isSupportedOn : ∀ x ∈ Ψ.support, ChainTranslation.IsSupportedOn S' x
  /-- The values lie in `R`. -/
  mem_subring : ∀ x, Ψ x ∈ R
  /-- When `Q` holds, the conjugates of the values have summed size at most `B`. -/
  sum_le : Q → ∀ τ : ℂ ≃+* ℂ, ∑ x ∈ Ψ.support, ‖τ (Ψ x)‖ ≤ B
  /-- The glued tensor is jointly invariant. -/
  isInvariant :
    ChainTensor.IsInvariant W σ a b h₄ h₇ K p (W.gluedTensor P N c (chainSigns σ) last p Ψ)

variable {W σ a b h₄ h₇ P N} {c : ℂ} {last : ∀ i, X (2 * i)} {p : ℕ}
  {K : ∀ j, Subgroup (finiteAdelicUnitaryGroup E (X j))} {α : 𝔸ᶠ[E]}
  {S S' : Set (HeightOneSpectrum (𝓞 E))} {R : Subring ℂ} {Q : Prop} {B B₁ B₂ : ℝ}
  {Ψ Ψ₁ Ψ₂ : ChainTranslation E X →₀ ℂ}

/-- The zero coefficient function is a chain datum for every nonnegative bound. -/
theorem isChainDatum_zero (hB : 0 ≤ B) :
    IsChainDatum W σ a b h₄ h₇ P N c last p K α S S' R Q B 0 where
  isAdmissible := by simp
  isSupportedOn := by simp
  mem_subring _ := zero_mem R
  sum_le _ _ := by simpa using hB
  isInvariant := by rw [map_zero]; exact ChainTensor.isInvariant_zero

/-- With no places to glue at, the glued vacuum of a translation is its plain vacuum. -/
theorem gluedVacuum_empty (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i))
    (p : ℕ) (x : ChainTranslation E X) :
    W.gluedVacuum ∅ N c s last p x = W.plainVacuum c s p x := by
  simp_rw [gluedVacuum_def, plainVacuum_def, doubleLiftGluing_tmul]
  congr 1
  funext i
  rw [Fintype.sum_subsingleton _ 0]
  have hC : poleColumn ∅ N (last i)
      (0 : X (2 * i + 1) → (∅ : Finset (HeightOneSpectrum (𝓞 E))) → ZMod N) = 0 :=
    funext fun q ↦ by simp [poleColumn_apply, residueOverN_zero]
  have hR : poleRow ∅ N (last ((i : ℕ) + 1))
      (0 : X (2 * i + 1) → (∅ : Finset (HeightOneSpectrum (𝓞 E))) → ZMod N) = 0 :=
    funext fun q ↦ by simp [poleRow_apply, residueOverN_zero]
  rw [hC, hR, finHeisenbergOp_zero, finHeisenbergOp_zero]
  rfl

/-- **A nonzero chain datum**: with no places to glue at, the trivial characters and levels `K_j`
inside the integral points, the coefficient `1` at the zero translation is a chain datum for every
bound `B ≥ 1`. -/
theorem isChainDatum_single_zero (hK : ∀ j, K j ≤ integralAdelicUnitaryGroup E (X j))
    (hB : 1 ≤ B) :
    IsChainDatum W σ 1 1 h₄ h₇ ∅ N c last p K α S S' R Q B (Finsupp.single 0 1) where
  isAdmissible x hx := (Finsupp.mem_support_single ..).1 hx |>.1 ▸
    ChainTranslation.isAdmissible_zero
  isSupportedOn x hx := (Finsupp.mem_support_single ..).1 hx |>.1 ▸
    ChainTranslation.isSupportedOn_zero
  mem_subring x := by
    classical
    rw [Finsupp.single_apply]
    split_ifs
    exacts [one_mem R, zero_mem R]
  sum_le _ τ := by simpa using hB
  isInvariant := by
    rw [gluedTensor_single, one_smul, gluedVacuum_empty]
    exact ChainTensor.isInvariant_plainVacuum_zero hK c

/-- A chain datum for the bound `B` is one for every larger bound. -/
theorem IsChainDatum.mono (h : IsChainDatum W σ a b h₄ h₇ P N c last p K α S S' R Q B Ψ)
    {B' : ℝ} (hB : B ≤ B') : IsChainDatum W σ a b h₄ h₇ P N c last p K α S S' R Q B' Ψ :=
  { h with sum_le := fun hQ τ ↦ (h.sum_le hQ τ).trans hB }

open scoped Classical in
/-- **The sum of chain data is a chain datum**: if `Ψ₁`, `Ψ₂` are chain data with bounds `B₁`,
`B₂`, then `Ψ₁ + Ψ₂` is a chain datum with bound `B₁ + B₂`. -/
theorem IsChainDatum.add (h₁ : IsChainDatum W σ a b h₄ h₇ P N c last p K α S S' R Q B₁ Ψ₁)
    (h₂ : IsChainDatum W σ a b h₄ h₇ P N c last p K α S S' R Q B₂ Ψ₂) :
    IsChainDatum W σ a b h₄ h₇ P N c last p K α S S' R Q (B₁ + B₂) (Ψ₁ + Ψ₂) where
  isAdmissible x hx :=
    (Finset.mem_union.1 (Finsupp.support_add hx)).elim (h₁.isAdmissible x) (h₂.isAdmissible x)
  isSupportedOn x hx :=
    (Finset.mem_union.1 (Finsupp.support_add hx)).elim (h₁.isSupportedOn x) (h₂.isSupportedOn x)
  mem_subring x := add_mem (h₁.mem_subring x) (h₂.mem_subring x)
  sum_le hQ τ :=
    (sum_norm_add_le τ Ψ₁ Ψ₂).trans (add_le_add (h₁.sum_le hQ τ) (h₂.sum_le hQ τ))
  isInvariant := by rw [map_add]; exact h₁.isInvariant.add h₂.isInvariant

end ChainDatum

section WeakChainDatum

variable {E : Type*} [Field E] [NumberField E] {X : ℕ → Type*}
  {H G V D : ℕ → Type*} [∀ j, Group (H j)] [∀ j, Group (G j)] [∀ j, TopologicalSpace (G j)]
  [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, AddCommMonoid (D j)]
  [∀ j, Module ℂ (D j)] {φ : ∀ j, H j →* G j} {ρ : ∀ j, Representation ℂ (H j) (V j)}
  (k : ∀ j, Representation.CoindKernel (φ j) (φ (j + 1)) (ρ j) (ρ (j + 1)) (D j))

/-- `Ψ` is a **weak chain datum** for the kernels `k_j` with data `v_j`, the levels `K_j`, `m`
lifts, the admissibility data `α`, `S`, the subring `R` of `ℂ`, the condition `Q` and the bound
`B` if every translation in its support is admissible for `α` and `S`, its values lie in `R`,
`∑_y ‖τ (Ψ y)‖ ≤ B` for every automorphism `τ` of `ℂ` when `Q` holds, and the family
`(Ψ(y) • id, (v_j(y))_j)`, `y` in the support, is jointly invariant. -/
structure IsWeakChainDatum (K : ∀ j, Subgroup (G j)) (m : ℕ)
    (v : ChainTranslation E X → ∀ j, D j) (α : 𝔸ᶠ[E]) (S : Set (HeightOneSpectrum (𝓞 E)))
    (R : Subring ℂ) (Q : Prop) (B : ℝ) (Ψ : ChainTranslation E X →₀ ℂ) : Prop where
  /-- Every translation in the support is admissible for `α` and `S`. -/
  isAdmissible : ∀ y ∈ Ψ.support, ChainTranslation.IsAdmissible α S y
  /-- The values lie in `R`. -/
  mem_subring : ∀ y, Ψ y ∈ R
  /-- When `Q` holds, the conjugates of the values have summed size at most `B`. -/
  sum_le : Q → ∀ τ : ℂ ≃+* ℂ, ∑ y ∈ Ψ.support, ‖τ (Ψ y)‖ ≤ B
  /-- The family `(Ψ(y) • id, (v_j(y))_j)` is jointly invariant. -/
  isJointlyInvariant : Representation.CoindKernel.IsJointlyInvariant k K m Ψ.support
    (fun y ↦ Ψ y • LinearMap.id) v

variable {k} {K : ∀ j, Subgroup (G j)} {m : ℕ} {v : ChainTranslation E X → ∀ j, D j}
  {α : 𝔸ᶠ[E]} {S : Set (HeightOneSpectrum (𝓞 E))} {R : Subring ℂ} {Q : Prop} {B : ℝ}
  {Ψ : ChainTranslation E X →₀ ℂ}

/-- The zero coefficient function is a weak chain datum for every nonnegative bound. -/
theorem isWeakChainDatum_zero (hB : 0 ≤ B) : IsWeakChainDatum k K m v α S R Q B 0 where
  isAdmissible := by simp
  mem_subring _ := zero_mem R
  sum_le _ _ := by simpa using hB
  isJointlyInvariant :=
    (Representation.CoindKernel.isJointlyInvariant_iff ..).2 fun _ _ _ _ ↦ by simp

/-- A weak chain datum for the bound `B` is one for every larger bound. -/
theorem IsWeakChainDatum.mono (h : IsWeakChainDatum k K m v α S R Q B Ψ) {B' : ℝ}
    (hB : B ≤ B') : IsWeakChainDatum k K m v α S R Q B' Ψ :=
  { h with sum_le := fun hQ τ ↦ (h.sum_le hQ τ).trans hB }

/-- **A weak chain datum at free levels is a plain sum over tuples of classes.** Let `Ψ` be a weak
chain datum, let the levels `K_j`, `j < m`, be free and let `f` be fixed by `K_0`. Then
`∑_y Ψ(y) • (lift_{v_{m-1}(y)} ∘ ⋯ ∘ lift_{v_0(y)}) f (g_m)` is the sum, over the tuples `c` of
classes in `φ(H_j) \ G_j / K_j`, `j < m`, of `∑_y Ψ(y) • kernelProduct (v y) f q m`, where `q`
lists representatives of the `c_j` and then the points `g_j`, `j ≥ m`. -/
theorem IsWeakChainDatum.sum_compUpTo_eq_finsum [∀ j, SeparatelyContinuousMul (G j)]
    [∀ j, Module ℚ (V j)] (h : IsWeakChainDatum k K m v α S R Q B Ψ)
    (hK : ∀ j, HasFiniteType (φ j).range (K j))
    (h_free : ∀ j < m, ∀ g : G j, mackeySubgroup g (K j) (φ j).range = ⊥)
    {f : (Representation.coind (φ 0) (ρ 0)).smoothVectors.toSubmodule}
    (hf : K 0 ≤ rightTranslationStabilizer f.val.val) (g : ∀ j, G j) :
    ∑ y ∈ Ψ.support, Ψ y •
        (LinearMap.compUpTo (fun j ↦ (k j).lift (hK j) (v y j)) m f).val.val (g m) =
      ∑ᶠ c : ∀ j : Fin m, DoubleCoset.Quotient ((φ j).range : Set (G j)) (K j),
        ∑ y ∈ Ψ.support, Ψ y • Representation.CoindKernel.kernelProduct k (v y) f
          (fun j ↦ if h : j < m then (c ⟨j, h⟩).out else g j) m := by
  simpa using h.isJointlyInvariant.sum_compUpTo_eq_finsum k hK h_free hf g

end WeakChainDatum

end WeilData

end TauCeti
