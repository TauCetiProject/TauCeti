/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.OrderQuotient.Arc
public import TauCeti.Algebra.Lie.Current.Sugawara.Basic
public import TauCeti.Algebra.Lie.Killing.SymmetricAlgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symbol
import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.Symbol

/-!
# The symbols of the Segal--Sugawara modes and of central elements

Let `L` be a finite-dimensional Lie algebra over a field `K` with nondegenerate Killing form, let
`Û = lim_N U / I_N` be the completed enveloping algebra of the residue central extension `ĝ` of an
invariant symmetric form on `L` at a central value, and let `Sₙ ∈ Û` be the Segal--Sugawara modes
(`TauCeti.CurrentAlgebra.sugawaraMode`).

The associated graded of `U / I_N` is the symmetric algebra of the quotient of `ĝ` by the central
line and the currents of order at least `N`, which is the arc algebra of `S(L)`
(`TauCeti.CurrentAlgebra.orderExtensionArcEquiv`). The class of `Sₙ` in `U / I_N` is represented by
the finite sum `∑ᵢ ∑ₘ :(xᵢ tᵐ) (yᵢ tⁿ⁻ᵐ):` for Killing-dual bases `xᵢ`, `yᵢ` of `L`. Its symbol
`∑ᵢ ∑ₘ xᵢ⁽ᴺ⁻¹⁻ᵐ⁾ yᵢ⁽ᴺ⁻¹⁻ⁿ⁺ᵐ⁾` is, by the Leibniz rule for jet coordinates, the jet coordinate of
order `2 N - 2 - n` of the quadratic Casimir element `Ω = ∑ᵢ xᵢ yᵢ` in `S(L)`.

The symbol of an element of the center of `Û` is an invariant of the formal currents `L⟦u⟧` in the
arc algebra. This holds at every central value and for every Lie algebra `L` over a field. It is
stated for an algebra `A` receiving `U(ĝ)`, with a left ideal whose preimage in `U(ĝ)` lies in the
preimage of `I_N` and which is stable under right multiplication by the currents of nonnegative
order. So it applies both to `Û` with the kernel of `Û → U / I_N`, and to the endomorphisms of the
vacuum module that commute with the action of the vertex center, with the left ideal of those that
kill the vacuum. If the symbols of a family of central elements generate these invariants, every
central element that is congruent to an element of the image of `U(ĝ)` is congruent to a polynomial
in the family.

## Main results

* `TauCeti.CurrentAlgebra.exists_symbol_sugawaraMode_eq_jetCoord`: the symbol of `Sₙ` in `U / I_N`
  is the jet coordinate `Ω⁽²ᴺ⁻²⁻ⁿ⁾`.
* `TauCeti.CurrentAlgebra.orderExtensionArcEquiv_symbol_mem_currentInvariants`: the symbols of
  central elements are invariants on arcs.
* `TauCeti.CurrentAlgebra.exists_sub_aeval_mem_of_currentInvariants_le`: central elements whose
  symbols generate the invariants on arcs generate, modulo the left ideal, the central elements
  congruent to an element of the image of `U(ĝ)`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §3.2
  for the Segal--Sugawara modes, and §3.3 and §4.3.2 for their symbols.
-/

public section

noncomputable section

open scoped TensorProduct
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι envelopingι_apply)

namespace TauCeti.CurrentAlgebra

open HasseSchmidtAlgebra

/-! ### Symbols of the modes -/

section Modes

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

local notation "c" => twoCocycleOfBilinear K L Φ hΦ hΦs
local notation "E" => LieAlgebra.ofTwoCocycle c
local notation "B" => orderExtensionLieSubalgebra Φ hΦ hΦs

/-- The mode `x ⊗ tᵐ` in the central extension, with central coordinate zero. -/
private def mode (x : L) (m : ℤ) : E := ofProd c (HahnSeries.single m (1 : K) ⊗ₜ[K] x, 0)

/-- The normally ordered product of two modes in `U(ĝ)`, in PBW filtration degree two. -/
private def modeProd (x y : L) (n m : ℤ) : pbwFiltration K E 2 :=
  if m < 0 then
    ⟨UniversalEnvelopingAlgebra.ι K (mode Φ hΦ hΦs x m) *
      UniversalEnvelopingAlgebra.ι K (mode Φ hΦ hΦs y (n - m)),
      mul_mem_pbwFiltration K E (ι_mem_pbwFiltration_one K E _) (ι_mem_pbwFiltration_one K E _)⟩
  else
    ⟨UniversalEnvelopingAlgebra.ι K (mode Φ hΦ hΦs y (n - m)) *
      UniversalEnvelopingAlgebra.ι K (mode Φ hΦ hΦs x m),
      mul_mem_pbwFiltration K E (ι_mem_pbwFiltration_one K E _) (ι_mem_pbwFiltration_one K E _)⟩

/-- The normally ordered product of two modes represents the normally ordered summand. -/
private theorem mk_modeProd (a : K) (x y : L) (n m : ℤ) :
    CentralQuotient.mk (centralElement c) a (modeProd Φ hΦ hΦs x y n m) =
      normalOrderedSummand Φ hΦ hΦs a 0 n m x y := by
  rw [normalOrderedSummand_apply, modeProd]
  split_ifs <;> simp [mode, envelopingι_apply, CentralQuotient.ι_apply]

/-- The symbol does not see the order of the two modes. -/
private theorem pbwSymbol_modeProd (x y : L) (n m : ℤ) :
    pbwSymbol K E 2 (modeProd Φ hΦ hΦs x y n m) =
      SymmetricAlgebra.ι K E (mode Φ hΦ hΦs x m) *
        SymmetricAlgebra.ι K E (mode Φ hΦ hΦs y (n - m)) := by
  have h (u v : E) : pbwSymbol K E 2 ⟨UniversalEnvelopingAlgebra.ι K u *
      UniversalEnvelopingAlgebra.ι K v, mul_mem_pbwFiltration K E (ι_mem_pbwFiltration_one K E u)
        (ι_mem_pbwFiltration_one K E v)⟩ = SymmetricAlgebra.ι K E u * SymmetricAlgebra.ι K E v := by
    rw [← pbwSymbol_ι, ← pbwSymbol_ι, ← pbwSymbol_mul]
  rw [modeProd]
  split_ifs
  · exact h _ _
  · rw [h, mul_comm]

/-- A representative of `Sₙ` modulo `I_N` in `U(ĝ)`, of filtration degree two: the finite sum
`∑ᵢ ∑ₘ :(xᵢ)ₘ (yᵢ)_{n-m}:` over the window `min (n + 1 - N) 0 ≤ m < N`. -/
private def sugawaraRepr [FiniteDimensional K L] [LieAlgebra.IsKilling K L] (n : ℤ) (N : ℕ) :
    pbwFiltration K E 2 :=
  ∑ i, ∑ m ∈ Finset.Ico (min (n + 1 - N) 0) (N : ℤ),
    modeProd Φ hΦ hΦs (Module.finBasis K L i) (killingDualBasis (Module.finBasis K L) i) n m

/-- The image in the arc algebra of the symbol of the normally ordered product of two modes, which
vanishes if one of the modes has order at least `N`. -/
private theorem orderExtensionArcEquiv_symbol_modeProd (x y : L) (n m : ℤ) {N : ℕ} (hm : m < N) :
    orderExtensionArcEquiv Φ hΦ hΦs N (SymmetricAlgebra.map K (B N).toSubmodule.mkQ
        (pbwSymbol K E 2 (modeProd Φ hΦ hΦs x y n m))) =
      if n + 1 - N ≤ m then jetCoord K ⊤ (SymmetricAlgebra.ι K L x) ((N : ℤ) - 1 - m).toNat *
        jetCoord K ⊤ (SymmetricAlgebra.ι K L y) ((N : ℤ) - 1 - (n - m)).toNat else 0 := by
  rw [pbwSymbol_modeProd, map_mul, map_mul, SymmetricAlgebra.map_apply_ι,
    SymmetricAlgebra.map_apply_ι, mode, mode, orderExtensionArcEquiv_ι_mkQ Φ hΦ hΦs hm]
  split_ifs with h
  · rw [orderExtensionArcEquiv_ι_mkQ Φ hΦ hΦs (by omega)]
  · have hmem : (B N).toSubmodule.mkQ (ofProd c (HahnSeries.single (n - m) (1 : K) ⊗ₜ[K] y, 0)) =
        0 := by
      simpa using single_tmul_mem_orderSubmodule K L (N := N) (by omega) 1 y
    rw [hmem, map_zero, map_zero, mul_zero]

variable [FiniteDimensional K L] [LieAlgebra.IsKilling K L]

/-- The representative `sugawaraRepr` has the class of `Sₙ` in `U / I_N`. -/
private theorem sugawaraMode_sub_mk_sugawaraRepr_mem (a : K) (n : ℤ) (N : ℕ) :
    sugawaraMode Φ hΦ hΦs a n - toCompletedEnveloping Φ hΦ hΦs a
      (CentralQuotient.mk (centralElement c) a (sugawaraRepr Φ hΦ hΦs n N)) ∈
        completedOrderLeftIdeal Φ hΦ hΦs a N := by
  rw [mem_completedOrderLeftIdeal, map_sub, limπ_toCompletedEnveloping,
    limπ_sugawaraMode (Module.finBasis K L), ← map_sub, ModuleTower.quotientsπ_eq_zero_iff]
  simp [sugawaraRepr, mk_modeProd]

/-- The symbol of the representative of `Sₙ` is a jet coordinate of the quadratic Casimir. -/
private theorem orderExtensionArcEquiv_symbol_sugawaraRepr {n : ℤ} {N : ℕ} (hn : n ≤ 2 * N - 2) :
    orderExtensionArcEquiv Φ hΦ hΦs N (SymmetricAlgebra.map K (B N).toSubmodule.mkQ
        (pbwSymbol K E 2 (sugawaraRepr Φ hΦ hΦs n N))) =
      jetCoord K ⊤ (symmetricCasimir K L) (2 * N - 2 - n).toNat := by
  rw [symmetricCasimir_eq_sum (Module.finBasis K L), ← universalDerivation_apply, map_sum]
  simp only [sugawaraRepr, map_sum, universalDerivation_apply, jetCoord_mul (n := ⊤) le_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun m hm ↦ orderExtensionArcEquiv_symbol_modeProd Φ hΦ hΦs _ _ n m
    (Finset.mem_Ico.1 hm).2, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun m ↦ (((N : ℤ) - 1 - m).toNat, ((N : ℤ) - 1 - (n - m)).toNat))
    (fun p ↦ (N : ℤ) - 1 - p.1) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    exact Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)
  · intro p hp
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [Finset.mem_filter, Finset.mem_Ico]
    omega
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    dsimp only
    omega
  · rintro ⟨p, q⟩ hp
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    exact Prod.ext (by dsimp only at this ⊢; omega) (by dsimp only at this ⊢; omega)
  · exact fun _ _ ↦ rfl

/-- **The symbols of the Segal--Sugawara modes.** For `n ≤ 2 N - 2` the mode `Sₙ` is represented in
`U / I_N` by an element of `U(ĝ)` of filtration degree two whose symbol, read in the arc algebra of
`S(L)`, is the jet coordinate `Ω⁽²ᴺ⁻²⁻ⁿ⁾` of the quadratic Casimir element `Ω`. -/
theorem exists_symbol_sugawaraMode_eq_jetCoord (a : K) {n : ℤ} {N : ℕ} (hn : n ≤ 2 * N - 2) :
    ∃ w : pbwFiltration K E 2,
      sugawaraMode Φ hΦ hΦs a n - toCompletedEnveloping Φ hΦ hΦs a
          (CentralQuotient.mk (centralElement c) a w) ∈ completedOrderLeftIdeal Φ hΦ hΦs a N ∧
        orderExtensionArcEquiv Φ hΦ hΦs N
            (SymmetricAlgebra.map K (B N).toSubmodule.mkQ (pbwSymbol K E 2 w)) =
          jetCoord K ⊤ (symmetricCasimir K L) (2 * N - 2 - n).toNat :=
  ⟨sugawaraRepr Φ hΦ hΦs n N, sugawaraMode_sub_mk_sugawaraRepr_mem Φ hΦ hΦs a n N,
    orderExtensionArcEquiv_symbol_sugawaraRepr Φ hΦ hΦs hn⟩

end Modes

/-! ### Symbols of central elements -/

section Center

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K} {N : ℕ}

local notation "c" => twoCocycleOfBilinear K L Φ hΦ hΦs
local notation "E" => LieAlgebra.ofTwoCocycle c
local notation "B" => orderExtensionLieSubalgebra Φ hΦ hΦs
local notation "J" => Submodule.span (UniversalEnvelopingAlgebra K E) (Set.range fun x : B N ↦
  UniversalEnvelopingAlgebra.ι K (x : E) -
    algebraMap K (UniversalEnvelopingAlgebra K E) (orderCharacter Φ hΦ hΦs a N x))

variable {A : Type*} [Ring A] [Algebra K A]

/-- **Symbols of central elements are invariants on arcs.** Let `f : U(ĝ) → A` be an algebra
homomorphism and `I` a left ideal of `A` whose preimage lies in the left ideal of `U(ĝ)` generated
by the `ι x - χ x` for `x` in `tᴺ L[[t]] ⊕ K`, that is, in the preimage of `I_N`, and which is
stable under right multiplication by the images of the currents `x tᵐ`, `m ≥ 0`. If a central
element `z` of `A` agrees modulo `I` with the image of an element `w` of `U(ĝ)` of filtration degree
`n`, then the symbol of `w` in degree `n`, read in the arc algebra of `S(L)`, is invariant under the
formal currents `L⟦u⟧`.

This applies to the completed enveloping algebra with the kernel of its projection to `U / I_N`,
and to the endomorphisms of the vacuum module that commute with the action of the vertex center,
with the left ideal of those that kill the vacuum. -/
theorem orderExtensionArcEquiv_symbol_mem_currentInvariants {n : ℕ}
    {f : UniversalEnvelopingAlgebra K E →ₐ[K] A} {I : Submodule A A}
    (hI : ∀ u, f u ∈ I → u ∈ J)
    (hcur : ∀ (m : ℕ) (x : L), ∀ y ∈ I, y * f (UniversalEnvelopingAlgebra.ι K
      (ofProd c (HahnSeries.single (m : ℤ) (1 : K) ⊗ₜ[K] x, 0))) ∈ I)
    (z : Subalgebra.center K A) (w : pbwFiltration K E n) (hw : (z : A) - f w ∈ I) :
    orderExtensionArcEquiv Φ hΦ hΦs N
        (SymmetricAlgebra.map K (B N).toSubmodule.mkQ (pbwSymbol K E n w)) ∈
      ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) := by
  rw [orderExtensionArcEquiv_mem_currentInvariants_iff]
  exact fun m x ↦ LieCharacter.map_mkQ_lieModuleDerivation_pbwSymbol_eq_zero
    (orderCharacter Φ hΦ hΦs a N) hI (hcur m x) (Subalgebra.mem_center_iff.1 z.property _).symm w hw

/-- **Generation of central elements from invariants on arcs.** Let `f : U(ĝ) → A` be an algebra
homomorphism and `I` a left ideal of `A` whose preimage is the left ideal of `U(ĝ)` generated by
the `ι x - χ x` for `x` in `tᴺ L[[t]] ⊕ K`, that is, the preimage of `I_N`, and which is stable
under right multiplication by the images of the currents `x tᵐ`, `m ≥ 0`. Let `ζ i` be central
elements of `A`, congruent modulo `I` to the images of elements `w i` of filtration degree `d i`.
If the symbols of the `w i`, read in the arc algebra of `S(L)`, generate the invariants of the
formal currents `L⟦u⟧`, then every central element congruent modulo `I` to an element of the image
of `U(ĝ)` is congruent modulo `I` to a polynomial in the `ζ i`. -/
theorem exists_sub_aeval_mem_of_currentInvariants_le {σ : Type*}
    {f : UniversalEnvelopingAlgebra K E →ₐ[K] A} {I : Submodule A A}
    (hI : ∀ u, f u ∈ I ↔ u ∈ J)
    (hcur : ∀ (m : ℕ) (x : L), ∀ y ∈ I, y * f (UniversalEnvelopingAlgebra.ι K
      (ofProd c (HahnSeries.single (m : ℤ) (1 : K) ⊗ₜ[K] x, 0))) ∈ I)
    (ζ : σ → Subalgebra.center K A) (d : σ → ℕ) (w : ∀ i, pbwFiltration K E (d i))
    (hζ : ∀ i, (ζ i : A) - f (w i) ∈ I)
    (hL : ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) ≤
      Algebra.adjoin K (Set.range fun i ↦ orderExtensionArcEquiv Φ hΦ hΦs N
        (SymmetricAlgebra.map K (B N).toSubmodule.mkQ (pbwSymbol K E (d i) (w i)))))
    (z : Subalgebra.center K A) {u : UniversalEnvelopingAlgebra K E} (hu : (z : A) - f u ∈ I) :
    ∃ p : MvPolynomial σ K, ((z - MvPolynomial.aeval ζ p : Subalgebra.center K A) : A) ∈ I := by
  refine LieCharacter.exists_sub_aeval_mem_of_forall_mem_adjoin (orderCharacter Φ hΦ hΦs a N)
    (fun u ↦ (hI u).2) ζ d w hζ (fun n y v hv ↦ ?_) z hu
  -- the symbol of a central element is an invariant, hence a polynomial in the given symbols
  have hinv := hL (orderExtensionArcEquiv_symbol_mem_currentInvariants (fun u ↦ (hI u).1) hcur
    y v hv)
  have hrange : (Set.range fun i ↦ orderExtensionArcEquiv Φ hΦ hΦs N
      (SymmetricAlgebra.map K (B N).toSubmodule.mkQ (pbwSymbol K E (d i) (w i)))) =
      (orderExtensionArcEquiv Φ hΦ hΦs N : _ →ₐ[K] _) '' Set.range fun i ↦
        SymmetricAlgebra.map K (B N).toSubmodule.mkQ (pbwSymbol K E (d i) (w i)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i ↦ by rw [Function.comp_apply, AlgEquiv.coe_toAlgHom])
  rw [hrange, ← AlgHom.map_adjoin] at hinv
  obtain ⟨y, hy, hyv⟩ := hinv
  exact (orderExtensionArcEquiv Φ hΦ hΦs N).injective hyv ▸ hy

end Center

end TauCeti.CurrentAlgebra
