/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.WittVector.FractionRing
public import TauCeti.RingTheory.WittVector.Ramified.StrictLift.PTypical
public import TauCeti.RingTheory.WittVector.ResidueField

import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.WittVector.FiniteField
import TauCeti.RingTheory.WittVector.TotallyRamified

/-!
# The completed maximal unramified extension as a ring of Witt vectors

Let `E` be a nonarchimedean local field with residue field `𝔽_q` and uniformizer `π`, and let
`Breve E` be the completion of its maximal unramified extension. Its residue field `k` is an
algebraic closure of `𝔽_q`, and its ring of integers is a strict lift of `k` along `π`
(`TauCeti.MaxUnramifiedCompletion.isStrictLift_integer`), so it is the ring `W_π(k)` of ramified
Witt vectors. The Frobenius of `W_π(k)` becomes the arithmetic Frobenius of `Breve E`
(`TauCeti.MaxUnramifiedCompletion.wittEquiv_frobenius`).

More generally let `ρ : S → k` be any strict lift of `k` along `π`. Then `S` is the ring of integers
of `Breve E` (`TauCeti.IsStrictLift.breveIntegerEquiv`), and inverting `π` in `S` gives `Breve E`
(`TauCeti.IsStrictLift.breveEquiv`). So `Breve E` is also `E ⊗ S`, the tensor product over the ring
of integers of `E` (`TauCeti.IsStrictLift.tensorEquiv`). The isomorphisms turn a lift of
`a ↦ a ^ q` into the arithmetic Frobenius. A strict lift of another algebraic closure of `𝔽_q`
becomes one of `k` by `TauCeti.IsStrictLift.algEquiv_comp`.

If `E` has characteristic zero, this applies to `S = 𝒪_E ⊗ W(k)`, the tensor product over `W(𝔽_q)`
(`TauCeti.MaxUnramifiedCompletion.isStrictLift_tensorReduction`). It gives the classical description
`Breve E = (𝒪_E ⊗ W(k))[1/π]`, in which the arithmetic Frobenius is `id ⊗ φ ^ f` for `q = p ^ f`.
The two maps out of `W(𝔽_q)` used here are the maps `W(𝔽_q) → 𝒪_E`
(`TauCeti.WittVector.existsUnique_comp_eq_constantCoeff`) and `W(𝔽_q) → W(k)` (`WittVector.map`)
lifting the identity of `𝔽_q` and the inclusion `𝔽_q → k`. They enter as algebra
structures, characterized by their constant coefficients.

## Main definitions

* `TauCeti.IsStrictLift.breveIntegerEquiv`: the isomorphism `S ≃ₐ[𝒪[E]] 𝒪[Breve E]` for a strict
  lift `S` of the residue field of `Breve E`.
* `TauCeti.IsStrictLift.breveEquiv`: the isomorphism `S[1/π] ≃ₐ[𝒪[E]] Breve E`.
* `TauCeti.IsStrictLift.tensorEquiv`: the isomorphism `E ⊗ S ≃ₐ[E] Breve E`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.isStrictLift_integer`: `𝒪[Breve E]` is a strict lift.
* `TauCeti.IsStrictLift.breveEquiv_frobenius` and `TauCeti.IsStrictLift.tensorEquiv_frobenius`:
  the comparisons with `Breve E` respect Frobenius.
* `TauCeti.MaxUnramifiedCompletion.isStrictLift_tensorReduction`: `𝒪_E ⊗ W(k)` is a strict lift.
* `TauCeti.MaxUnramifiedCompletion.breveIntegerEquiv_one_tmul_teichmuller` and
  `TauCeti.MaxUnramifiedCompletion.breveEquiv_tensorFrobenius`: in mixed characteristic
  the comparison sends `1 ⊗ [a]` to `[a]`, and `id ⊗ φ ^ f` to the arithmetic Frobenius.
* `TauCeti.MaxUnramifiedCompletion.breveEquiv_iterate_frobenius`: if `p` is a uniformizer of `E`,
  for instance if `E = ℚ_p`, then `Breve E` is the fraction field of `W(k)`, and its arithmetic
  Frobenius is `φ ^ f`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), §1.2.1.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §1.1.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter II, §5.
-/

public section

open IsLocalRing TensorProduct ValuativeRel
open scoped Isocrystal

namespace TauCeti

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]}

/-! ### The ring of integers of `Breve E` as a strict lift -/

namespace MaxUnramifiedCompletion

/-- **The ring of integers of `Breve E` is a strict lift of its residue field** along any
uniformizer `π` of `E`. -/
theorem isStrictLift_integer (hπ : 𝓂[E] = Ideal.span {π}) :
    IsStrictLift π (IsScalarTower.toAlgHom 𝒪[E] 𝒪[Breve E] 𝓀[Breve E]) := by
  have hirr :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).2 hπ).algebraMap_integer_breve
  have : PerfectRing 𝓀[Breve E] (Nat.card 𝓀[E]) := by
    obtain ⟨p, hp⟩ := CharP.exists 𝓀[E]
    have := Fintype.ofFinite 𝓀[E]
    obtain ⟨f, hp', hf⟩ := FiniteField.card 𝓀[E] p
    have : Fact p.Prime := ⟨hp'⟩
    rw [Nat.card_eq_fintype_card, hf]
    infer_instance
  exact isStrictLift_toAlgHom_residueField hirr.maximalIdeal_eq
    (mem_nonZeroDivisors_of_ne_zero hirr.ne_zero)

/-- **The Frobenius of ramified Witt vectors is the arithmetic Frobenius.** The isomorphism
`W_π(k) ≃ 𝒪[Breve E]`, for `k` the residue field of `Breve E`, carries the Witt vector Frobenius to
the arithmetic Frobenius. -/
@[simp]
theorem wittEquiv_frobenius [Fact (𝓂[E] = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors 𝒪[E])]
    (x : RamifiedWittVector π 𝓀[Breve E]) :
    (isStrictLift_integer (π := π) Fact.out).wittEquiv (RamifiedWittVector.frobenius x) =
      integerFrobenius E ((isStrictLift_integer (π := π) Fact.out).wittEquiv x) :=
  (isStrictLift_integer (π := π) Fact.out).wittEquiv_frobenius
    (σ := (integerFrobenius E : 𝒪[Breve E] →ₐ[𝒪[E]] 𝒪[Breve E]))
    (fun s ↦ by simp [ResidueField.algebraMap_eq]) x

end MaxUnramifiedCompletion

/-! ### Comparison of a strict lift with `Breve E` -/

namespace IsStrictLift

open MaxUnramifiedCompletion

variable [Fact (𝓂[E] = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors 𝒪[E])]
  {S : Type*} [CommRing S] [Algebra 𝒪[E] S] {ρ : S →ₐ[𝒪[E]] 𝓀[Breve E]}

/-- **A strict lift of the residue field of `Breve E` is the ring of integers of `Breve E`.** This
is the only `𝒪[E]`-algebra isomorphism compatible with the reductions
(`residue_breveIntegerEquiv`, `eq_breveIntegerEquiv`). -/
noncomputable def breveIntegerEquiv (hρ : IsStrictLift π ρ) : S ≃ₐ[𝒪[E]] 𝒪[Breve E] :=
  hρ.algEquiv (isStrictLift_integer Fact.out)

/-- The comparison of a strict lift with `𝒪[Breve E]` is compatible with the reductions. -/
@[simp]
theorem residue_breveIntegerEquiv (hρ : IsStrictLift π ρ) (s : S) :
    residue 𝒪[Breve E] (hρ.breveIntegerEquiv s) = ρ s := by
  rw [← hρ.apply_algEquiv (isStrictLift_integer Fact.out) s, IsScalarTower.toAlgHom_apply,
    ResidueField.algebraMap_eq, breveIntegerEquiv]

/-- The inverse of the comparison with `𝒪[Breve E]` is compatible with the reductions. -/
@[simp]
theorem apply_breveIntegerEquiv_symm (hρ : IsStrictLift π ρ) (y : 𝒪[Breve E]) :
    ρ (hρ.breveIntegerEquiv.symm y) = residue 𝒪[Breve E] y := by
  rw [← hρ.residue_breveIntegerEquiv, AlgEquiv.apply_symm_apply]

/-- The comparison of a strict lift with `𝒪[Breve E]` is compatible with the isomorphisms of both
with the ramified Witt vectors. -/
@[simp]
theorem breveIntegerEquiv_wittEquiv (hρ : IsStrictLift π ρ)
    (x : RamifiedWittVector π 𝓀[Breve E]) :
    hρ.breveIntegerEquiv (hρ.wittEquiv x) = (isStrictLift_integer (π := π) Fact.out).wittEquiv x :=
  hρ.algEquiv_wittEquiv (isStrictLift_integer (π := π) Fact.out) x

/-- `breveIntegerEquiv` is the only `𝒪[E]`-algebra map compatible with the reductions. -/
theorem eq_breveIntegerEquiv (hρ : IsStrictLift π ρ) {g : S →ₐ[𝒪[E]] 𝒪[Breve E]}
    (hg : ∀ s, residue 𝒪[Breve E] (g s) = ρ s) : g = hρ.breveIntegerEquiv :=
  hρ.eq_algEquiv (isStrictLift_integer Fact.out) fun s ↦ by
    simpa [ResidueField.algebraMap_eq] using hg s

/-- The comparison of a strict lift with `𝒪[Breve E]` carries a lift of `a ↦ a ^ q` to the
arithmetic Frobenius. -/
theorem breveIntegerEquiv_frobenius (hρ : IsStrictLift π ρ) {σ : S →ₐ[𝒪[E]] S}
    (hσ : ∀ s, ρ (σ s) = ρ s ^ Nat.card 𝓀[E]) (s : S) :
    hρ.breveIntegerEquiv (σ s) = integerFrobenius E (hρ.breveIntegerEquiv s) :=
  hρ.algEquiv_frobenius (isStrictLift_integer Fact.out) hσ
    (σ' := (integerFrobenius E : 𝒪[Breve E] →ₐ[𝒪[E]] 𝒪[Breve E]))
    (fun s ↦ by simp [ResidueField.algebraMap_eq]) s

section Localization

variable (F : Type*) [CommRing F] [Algebra S F] [IsLocalization.Away (algebraMap 𝒪[E] S π) F]
  [Algebra 𝒪[E] F] [IsScalarTower 𝒪[E] S F]

/-- **Inverting `π` in a strict lift of the residue field of `Breve E` gives `Breve E`.** The
isomorphism `S[1/π] ≃ Breve E` extends `breveIntegerEquiv` (`breveEquiv_algebraMap`). -/
noncomputable def breveEquiv (hρ : IsStrictLift π ρ) : F ≃ₐ[𝒪[E]] Breve E :=
  have : IsLocalization.Away (algebraMap 𝒪[E] 𝒪[Breve E] π) (Breve E) :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).2 Fact.out).isLocalizationAway_breve
  IsLocalization.algEquivOfAlgEquiv F (Breve E) hρ.breveIntegerEquiv
    (M := .powers (algebraMap 𝒪[E] S π)) (T := .powers (algebraMap 𝒪[E] 𝒪[Breve E] π))
    (by simp [Submonoid.map_powers])

variable {F}

@[simp]
theorem breveEquiv_algebraMap (hρ : IsStrictLift π ρ) (s : S) :
    hρ.breveEquiv F (algebraMap S F s) = (hρ.breveIntegerEquiv s : Breve E) := by
  have : IsLocalization.Away (algebraMap 𝒪[E] 𝒪[Breve E] π) (Breve E) :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).2 Fact.out).isLocalizationAway_breve
  rw [breveEquiv]
  exact IsLocalization.algEquivOfAlgEquiv_eq ..

@[simp]
theorem breveEquiv_symm_coe (hρ : IsStrictLift π ρ) (y : 𝒪[Breve E]) :
    (hρ.breveEquiv F).symm (y : Breve E) = algebraMap S F (hρ.breveIntegerEquiv.symm y) := by
  rw [AlgEquiv.symm_apply_eq, breveEquiv_algebraMap, AlgEquiv.apply_symm_apply]

/-- `breveEquiv` takes the image of an element of `𝒪[E]`, for instance the uniformizer `π`, to its
image in `Breve E`. -/
@[simp]
theorem breveEquiv_algebraMap_integer (hρ : IsStrictLift π ρ) (a : 𝒪[E]) :
    hρ.breveEquiv F (algebraMap 𝒪[E] F a) = algebraMap E (Breve E) a :=
  ((hρ.breveEquiv F).commutes a).trans (IsScalarTower.algebraMap_apply 𝒪[E] E (Breve E) a)

/-- If `S[1/π]` is an `E`-algebra, compatibly with its structure of an `𝒪[E]`-algebra, then
`breveEquiv` is a map of `E`-algebras. -/
@[simp]
theorem breveEquiv_algebraMap_base [Algebra E F] [IsScalarTower 𝒪[E] E F] (hρ : IsStrictLift π ρ)
    (c : E) : hρ.breveEquiv F (algebraMap E F c) = algebraMap E (Breve E) c :=
  -- `AlgEquiv.extendScalarsOfIsLocalization` does not change the underlying map, by definition.
  ((hρ.breveEquiv F).extendScalarsOfIsLocalization E (nonZeroDivisors 𝒪[E])).commutes c

/-- `breveEquiv` is the only `𝒪[E]`-algebra map which extends `breveIntegerEquiv`. -/
theorem eq_breveEquiv (hρ : IsStrictLift π ρ) {g : F →ₐ[𝒪[E]] Breve E}
    (hg : ∀ s, g (algebraMap S F s) = (hρ.breveIntegerEquiv s : Breve E)) :
    g = (hρ.breveEquiv F).toAlgHom :=
  AlgHom.toRingHom_injective <|
    IsLocalization.ringHom_ext (.powers (algebraMap 𝒪[E] S π)) <|
      RingHom.ext fun s ↦ (hg s).trans (hρ.breveEquiv_algebraMap s).symm

/-- **Frobenius in the comparison with `Breve E`.** Let `σ` lift `a ↦ a ^ q` to a strict lift `S`,
and let `τ` be an endomorphism of `S[1/π]` extending `σ`. Then the isomorphism `S[1/π] ≃ Breve E`
carries `τ` to the arithmetic Frobenius. -/
theorem breveEquiv_frobenius (hρ : IsStrictLift π ρ) {σ : S →ₐ[𝒪[E]] S}
    (hσ : ∀ s, ρ (σ s) = ρ s ^ Nat.card 𝓀[E]) {τ : F →+* F}
    (hτ : ∀ s, τ (algebraMap S F s) = algebraMap S F (σ s)) (x : F) :
    hρ.breveEquiv F (τ x) = frobenius E (hρ.breveEquiv F x) := by
  have h : (hρ.breveEquiv F : F →+* Breve E).comp τ =
      (frobenius E : Breve E →+* Breve E).comp (hρ.breveEquiv F : F →+* Breve E) := by
    refine IsLocalization.ringHom_ext (.powers (algebraMap 𝒪[E] S π)) (RingHom.ext fun s ↦ ?_)
    simp [hτ, hρ.breveIntegerEquiv_frobenius hσ]
  exact RingHom.congr_fun h x

end Localization

section Tensor

attribute [local instance] Algebra.TensorProduct.rightAlgebra

omit [Fact (π ∈ nonZeroDivisors 𝒪[E])] in
variable (π) in
private theorem isLocalizationAway_uniformizer : IsLocalization.Away π E :=
  ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).2
    Fact.out).isLocalizationAway_fractionRing

/-- **Extending scalars to `E` in a strict lift of the residue field of `Breve E` gives `Breve E`.**
The `E`-algebra isomorphism `E ⊗ S ≃ Breve E` extends `breveIntegerEquiv` (`tensorEquiv_tmul`). -/
noncomputable def tensorEquiv (hρ : IsStrictLift π ρ) : E ⊗[𝒪[E]] S ≃ₐ[E] Breve E :=
  haveI := isLocalizationAway_uniformizer π
  (hρ.breveEquiv _).extendScalarsOfIsLocalization E (nonZeroDivisors 𝒪[E])

-- Mathlib's `AlgEquiv.extendScalarsOfIsLocalization_apply`, stated for `tensorEquiv`. It cannot be
-- used in `rw` directly: `breveEquiv` and `extendScalarsOfIsLocalization` find the action of `𝒪[E]`
-- on `Breve E` in two ways, which agree only by unfolding.
private theorem tensorEquiv_apply [IsLocalization.Away π E] (hρ : IsStrictLift π ρ)
    (x : E ⊗[𝒪[E]] S) : hρ.tensorEquiv x = hρ.breveEquiv _ x :=
  AlgEquiv.extendScalarsOfIsLocalization_apply ..

/-- The isomorphism `E ⊗ S ≃ Breve E` sends `c ⊗ s` to `c` times the image of `s` in the ring of
integers of `Breve E`. -/
@[simp]
theorem tensorEquiv_tmul (hρ : IsStrictLift π ρ) (c : E) (s : S) :
    hρ.tensorEquiv (c ⊗ₜ s) = c • (hρ.breveIntegerEquiv s : Breve E) := by
  have := isLocalizationAway_uniformizer π
  rw [tmul_eq_smul_one_tmul, map_smul, tensorEquiv_apply,
    ← Algebra.TensorProduct.right_algebraMap_apply, breveEquiv_algebraMap]

@[simp]
theorem tensorEquiv_symm_coe (hρ : IsStrictLift π ρ) (y : 𝒪[Breve E]) :
    hρ.tensorEquiv.symm (y : Breve E) = 1 ⊗ₜ hρ.breveIntegerEquiv.symm y := by
  rw [AlgEquiv.symm_apply_eq, tensorEquiv_tmul, AlgEquiv.apply_symm_apply, one_smul]

/-- Let `σ` lift `a ↦ a ^ q` to a strict lift `S`. Then the isomorphism `E ⊗ S ≃ Breve E` carries
`id ⊗ σ` to the arithmetic Frobenius. -/
theorem tensorEquiv_frobenius (hρ : IsStrictLift π ρ) {σ : S →ₐ[𝒪[E]] S}
    (hσ : ∀ s, ρ (σ s) = ρ s ^ Nat.card 𝓀[E]) (x : E ⊗[𝒪[E]] S) :
    hρ.tensorEquiv (Algebra.TensorProduct.map (AlgHom.id E E) σ x) =
      frobenius E (hρ.tensorEquiv x) := by
  have := isLocalizationAway_uniformizer π
  rw [tensorEquiv_apply, tensorEquiv_apply]
  exact hρ.breveEquiv_frobenius hσ
    (τ := (Algebra.TensorProduct.map (AlgHom.id E E) σ).toRingHom)
    (fun s ↦ by simp [RingHom.algebraMap_toAlgebra]) x

end Tensor

end IsStrictLift

/-! ### Mixed characteristic -/

namespace MaxUnramifiedCompletion

/-- **`Breve E` for an absolutely unramified field `E`.** Suppose that `p` is a uniformizer of `E`,
and that the residue field of `E` has `p ^ f` elements. Let `k` be the residue field of `Breve E`,
and let `W(k)` be an `𝒪[E]`-algebra, compatibly with the reductions to `k`. Then the isomorphism
`W(k)[1/p] ≃ Breve E` carries the power `φ ^ f` of the Witt vector Frobenius to the arithmetic
Frobenius. -/
theorem breveEquiv_iterate_frobenius {p : ℕ} [Fact p.Prime] [CharP 𝓀[E] p]
    [Fact (𝓂[E] = Ideal.span {(p : 𝒪[E])})] [Fact ((p : 𝒪[E]) ∈ nonZeroDivisors 𝒪[E])]
    [Algebra 𝒪[E] (WittVector p 𝓀[Breve E])] {ρ : WittVector p 𝓀[Breve E] →ₐ[𝒪[E]] 𝓀[Breve E]}
    (hρ : ∀ x, ρ x = x.coeff 0) {f : ℕ} (hf : Nat.card 𝓀[E] = p ^ f) (x : K(p, 𝓀[Breve E])) :
    (WittVector.isStrictLift_constantCoeff hρ).breveEquiv K(p, 𝓀[Breve E])
        (φ(p, 𝓀[Breve E])^[f] x) =
      frobenius E ((WittVector.isStrictLift_constantCoeff hρ).breveEquiv K(p, 𝓀[Breve E]) x) := by
  rw [← RingHom.coe_pow]
  refine (WittVector.isStrictLift_constantCoeff hρ).breveEquiv_frobenius
    (σ := (WittVector.frobeniusPowAlgEquiv 𝓀[Breve E] Fact.out hf).toAlgHom) (fun s ↦ ?_)
    (fun s ↦ ?_) x
  · rw [hρ, hρ, AlgEquiv.coe_toAlgHom, WittVector.coeff_frobeniusPowAlgEquiv]
  · rw [RingHom.coe_pow, AlgEquiv.coe_toAlgHom, WittVector.frobeniusPowAlgEquiv_apply]
    -- `φ(p, k)` is the ring homomorphism underlying `FractionRing.frobenius p k`.
    exact _root_.WittVector.FractionRing.iterate_frobenius_algebraMap f s

/-- If `𝒪[E] ⊗ W(k)`, over some ring `O₀`, is a strict lift of the residue field `k` of `Breve E`,
then the isomorphism `𝒪[E] ⊗ W(k) ≃ 𝒪[Breve E]` carries `1 ⊗ [a]` to the Teichmüller representative
of `a`, the image of `[a]` under `W_π(k) ≃ 𝒪[Breve E]`. For `O₀ = W(𝔽_q)` the hypothesis is
`isStrictLift_tensorReduction`. -/
@[simp]
theorem breveIntegerEquiv_one_tmul_teichmuller [Fact (𝓂[E] = Ideal.span {π})]
    [Fact (π ∈ nonZeroDivisors 𝒪[E])] {p : ℕ} [Fact p.Prime] {O₀ : Type*} [CommRing O₀]
    [Algebra O₀ 𝒪[E]] [Algebra O₀ (WittVector p 𝓀[Breve E])]
    {hk : ∀ x : O₀, (algebraMap O₀ (WittVector p 𝓀[Breve E]) x).coeff 0 =
      algebraMap 𝒪[E] 𝓀[Breve E] (algebraMap O₀ 𝒪[E] x)}
    (h : IsStrictLift π (WittVector.tensorReduction hk)) (a : 𝓀[Breve E]) :
    h.breveIntegerEquiv (1 ⊗ₜ WittVector.teichmuller p a) =
      (isStrictLift_integer (π := π) Fact.out).wittEquiv (RamifiedWittVector.teichmuller a) := by
  rw [← WittVector.wittEquiv_tensorReduction_teichmuller hk h, h.breveIntegerEquiv_wittEquiv]

variable {p : ℕ} [Fact p.Prime] [Algebra (WittVector p 𝓀[E]) 𝒪[E]]
  [Algebra (WittVector p 𝓀[E]) (WittVector p 𝓀[Breve E])]
  (hO : ∀ x : WittVector p 𝓀[E], residue 𝒪[E] (algebraMap _ 𝒪[E] x) = x.coeff 0)
  (hW : ∀ x : WittVector p 𝓀[E], (algebraMap _ (WittVector p 𝓀[Breve E]) x).coeff 0 =
    algebraMap 𝓀[E] 𝓀[Breve E] (x.coeff 0))
include hO hW

/-- The maps `W(𝔽_q) → W(k) → k` and `W(𝔽_q) → 𝒪[E] → k` agree if `W(𝔽_q) → W(k)` and
`W(𝔽_q) → 𝒪[E]` lift the inclusion `𝔽_q → k` and the identity of `𝔽_q`. -/
theorem coeff_zero_algebraMap_wittVector (x : WittVector p 𝓀[E]) :
    (algebraMap _ (WittVector p 𝓀[Breve E]) x).coeff 0 =
      algebraMap 𝒪[E] 𝓀[Breve E] (algebraMap _ 𝒪[E] x) := by
  rw [hW, ← hO, ValuativeExtension.residueField_algebraMap_residue,
    IsScalarTower.algebraMap_apply 𝒪[E] 𝒪[Breve E] 𝓀[Breve E], ResidueField.algebraMap_eq]

variable [CharZero E]

/-- **`𝒪_E ⊗ W(k)` is a strict lift.** Let `E` have characteristic zero and residue field `𝔽_q`,
let `k` be the residue field of `Breve E`, and let `W(𝔽_q) → 𝒪[E]` and `W(𝔽_q) → W(k)` lift the
identity of `𝔽_q` and the inclusion `𝔽_q → k`. Then `𝒪[E] ⊗ W(k)`, over `W(𝔽_q)`, is a strict lift
of `k` along any uniformizer of `E`. Hence it is the ring of integers of `Breve E`, by
`TauCeti.IsStrictLift.breveIntegerEquiv`. -/
theorem isStrictLift_tensorReduction (hπ : 𝓂[E] = Ideal.span {π}) :
    IsStrictLift π (WittVector.tensorReduction (coeff_zero_algebraMap_wittVector hO hW)) := by
  have := (algebraMap (WittVector p 𝓀[E]) 𝒪[E]).charP_of_wittVector
  have := WittVector.moduleFinite_of_residue_algebraMap hO
  have := WittVector.moduleFree_of_residue_algebraMap hO
  exact WittVector.isStrictLift_tensorReduction _ (WittVector.irreducible p).maximalIdeal_eq
    (WittVector.surjective_algebraMap_residueField hO) hπ

variable [CharP 𝓀[E] p] {f : ℕ} (hf : Nat.card 𝓀[E] = p ^ f)

/-- If `E` has residue field `𝔽_q` with `q = p ^ f`, then `id ⊗ φ ^ f` lifts `a ↦ a ^ q` to
`𝒪[E] ⊗ W(k)`, where `φ` is the Frobenius of `W(k)`. -/
private theorem tensorReduction_tensorFrobenius
    (t : 𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p 𝓀[Breve E]) :
    WittVector.tensorReduction (coeff_zero_algebraMap_wittVector hO hW)
        ((WittVector.tensorFrobenius 𝓀[Breve E] 𝒪[E] (WittVector.irreducible p).maximalIdeal_eq
          ((WittVector.natCard_residueField p _).trans hf)).toAlgHom t) =
      WittVector.tensorReduction (coeff_zero_algebraMap_wittVector hO hW) t ^ Nat.card 𝓀[E] := by
  have := WittVector.moduleFinite_of_residue_algebraMap hO
  rw [AlgEquiv.coe_toAlgHom]
  exact WittVector.tensorReduction_tensorFrobenius _ _
    (WittVector.surjective_algebraMap_residueField hO) _ t

variable [Fact (𝓂[E] = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors 𝒪[E])]

/-- **Frobenius on `𝒪_E ⊗ W(k)`.** If `E` has residue field `𝔽_q` with `q = p ^ f`, then the
isomorphism `𝒪[E] ⊗ W(k) ≃ 𝒪[Breve E]` carries `id ⊗ φ ^ f` to the arithmetic Frobenius, where `φ`
is the Frobenius of `W(k)`. -/
theorem breveIntegerEquiv_tensorFrobenius
    (t : 𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p 𝓀[Breve E]) :
    (isStrictLift_tensorReduction (π := π) hO hW Fact.out).breveIntegerEquiv
        (WittVector.tensorFrobenius 𝓀[Breve E] 𝒪[E]
          (WittVector.irreducible p).maximalIdeal_eq
          ((WittVector.natCard_residueField p _).trans hf) t) =
      integerFrobenius E
        ((isStrictLift_tensorReduction (π := π) hO hW Fact.out).breveIntegerEquiv t) := by
  rw [← AlgEquiv.coe_toAlgHom]
  exact (isStrictLift_tensorReduction (π := π) hO hW Fact.out).breveIntegerEquiv_frobenius
    (tensorReduction_tensorFrobenius hO hW hf) t

/-- **`Breve E` in mixed characteristic.** Let `F` be the localization `(𝒪[E] ⊗ W(k))[1/π]`, and let
`τ` be its endomorphism extending `id ⊗ φ ^ f`, where the residue field of `E` has `p ^ f` elements.
Then the isomorphism `F ≃ Breve E` carries `τ` to the arithmetic Frobenius. -/
theorem breveEquiv_tensorFrobenius {F : Type*} [CommRing F]
    [Algebra (𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p 𝓀[Breve E]) F]
    [IsLocalization.Away
      (algebraMap 𝒪[E] (𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p 𝓀[Breve E]) π) F]
    [Algebra 𝒪[E] F] [IsScalarTower 𝒪[E] (𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p 𝓀[Breve E]) F]
    {τ : F →+* F}
    (hτ : ∀ t : 𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p 𝓀[Breve E],
      τ (algebraMap _ F t) = algebraMap _ F (WittVector.tensorFrobenius 𝓀[Breve E] 𝒪[E]
        (WittVector.irreducible p).maximalIdeal_eq
        ((WittVector.natCard_residueField p _).trans hf) t)) (x : F) :
    (isStrictLift_tensorReduction (π := π) hO hW Fact.out).breveEquiv F (τ x) =
      frobenius E ((isStrictLift_tensorReduction (π := π) hO hW Fact.out).breveEquiv F x) :=
  (isStrictLift_tensorReduction (π := π) hO hW Fact.out).breveEquiv_frobenius
    (tensorReduction_tensorFrobenius hO hW hf)
    (fun t ↦ by rw [hτ, AlgEquiv.coe_toAlgHom]) x

end MaxUnramifiedCompletion

end TauCeti
