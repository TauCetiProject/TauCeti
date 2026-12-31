/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.Grading
public import TauCeti.Algebra.Lie.Current.Vacuum.Mode.Basic
public import TauCeti.Algebra.Lie.Current.Vacuum.Symbol
public import TauCeti.RingTheory.JetAlgebra.Laurent
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.LaurentSeries.Multiplication

/-!
# Symbols of the modes of vacuum states

Let `V` be the vacuum module and `Û = lim_N U / I_N` the completed enveloping algebra, at a central
value, of the residue central extension `ĝ` of `L((t))` attached to an invariant symmetric form on a
Lie algebra `L` over a field `K`. A state `v ∈ V` has modes `v₍ₘ₎ ∈ Û`
(`TauCeti.CurrentAlgebra.vacuumMode`). This file computes them modulo the kernel of `Û → U / I_N` up
to terms of lower filtration degree.

**Symbols.** The associated graded of `V = U / I₀`, and of every quotient `U / I_N`, for the
Poincaré--Birkhoff--Witt filtration is the arc algebra of `S(L)`, the algebra of functions on the
arcs `A(u) ∈ L*⟦u⟧`. Let `v` have the symbol `G` in degree `n`
(`TauCeti.CurrentAlgebra.HasVacuumSymbol`). Then the symbol in degree `n` of the field
`∑ₘ v₍ₘ₎ t⁻ᵐ⁻¹` in `U / I_N` is the function which takes an arc `A` to the value of `G` at the arc
`u ↦ B(t + u)`, where `B(t) = t⁻ᴺ A(t)`
(`TauCeti.CurrentAlgebra.HasVacuumSymbol.exists_symbol_vacuumMode`). This is the homomorphism
`TauCeti.ArcAlgebra.laurentLift` for the universal arc `TauCeti.ArcAlgebra.poleArc` with a pole of
order `N`.

For example, the field of `x₋₁|0⟩` is the current `∑ₘ xₘ t⁻ᵐ⁻¹`, and the symbol of `xₘ` in `U / I_N`
is the jet coordinate `x⁽ᴺ⁻¹⁻ᵐ⁾`, which is the coefficient of `t⁻ᵐ⁻¹` in `t⁻ᴺ ∑ₖ x⁽ᵏ⁾ tᵏ`. If `G` is
the function `P(A(0))` for an element `P` of `S(L)`, then `P` is homogeneous of degree `n` and the
symbol of the field is `P(t⁻ᴺ A(t)) = t⁻ⁿᴺ ∑ₖ P⁽ᵏ⁾ tᵏ`. So the symbol of `v₍ₘ₎` for `m < n N` is the
jet coordinate `P⁽ⁿᴺ⁻¹⁻ᵐ⁾`
(`TauCeti.CurrentAlgebra.HasVacuumSymbol.exists_symbol_vacuumMode_of_jetCoord`).

**Vanishing.** If `v` has conformal weight `d`, then `v₍ₘ₎` vanishes in `U / I_N` for `m ≥ d N`
(`TauCeti.CurrentAlgebra.vacuumMode_mem_completedOrderLeftIdeal`).

**Method.** The field of `x₋ₖ₋₁ v` is the normally ordered product of the Hasse derivative of order
`k` of the current of `x` and the field of `v`. On symbols this is the product, and we argue by
induction on the filtration degree.

## Main results

* `TauCeti.CurrentAlgebra.vacuumMode_mem_completedOrderLeftIdeal`: vanishing of modes of high index
  in `U / I_N`.
* `TauCeti.CurrentAlgebra.HasVacuumSymbol.exists_symbol_vacuumMode`: the symbol of the field of a
  state.
* `TauCeti.CurrentAlgebra.HasVacuumSymbol.exists_symbol_vacuumMode_of_jetCoord`: the case of the
  function `P(A(0))` on arcs.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §3.2 for
  the modes of vacuum states in the completed enveloping algebra, and §4.3.2 for their symbols.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries VertexOperator
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι envelopingι_apply)

attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

open HasseSchmidtAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

local notation "c" => twoCocycleOfBilinear K L Φ hΦ hΦs
local notation "E" => LieAlgebra.ofTwoCocycle c
local notation "B" => orderExtensionLieSubalgebra Φ hΦ hΦs
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "𝒜" => ArcAlgebra K (SymmetricAlgebra K L)
local notation "I[" N "]" => completedOrderLeftIdeal Φ hΦ hΦs a N
local notation "ι[" x "," n "]" => toCompletedEnveloping Φ hΦ hΦs a
  (envelopingι (twoCocycleOfBilinear K L Φ hΦ hΦs) a (HahnSeries.single n (1 : K) ⊗ₜ[K] x))

/-! ### Vanishing of modes of high index -/

/-- **Vanishing of modes of high index.** If the state `v` has conformal weight `d`, then its modes
`v₍ₘ₎` with `m ≥ d N` vanish in `U / I_N`. -/
theorem vacuumMode_mem_completedOrderLeftIdeal {d N : ℕ} {v : VacuumModule Φ hΦ hΦs a}
    (hv : v ∈ vacuumDegreePiece Φ hΦ hΦs a d) {m : ℤ} (hm : (d * N : ℕ) ≤ m) :
    vacuumMode m v ∈ completedOrderLeftIdeal Φ hΦ hΦs a N := by
  let S (d : ℕ) : Submodule K (VacuumModule Φ hΦ hΦs a) :=
    ⨅ (m : ℤ) (_ : ((d * N : ℕ) : ℤ) ≤ m),
      ((completedOrderLeftIdeal Φ hΦ hΦs a N).restrictScalars K).comap (vacuumMode m)
  have hS {d : ℕ} {v : VacuumModule Φ hΦ hΦs a} : v ∈ S d ↔ ∀ m : ℤ, ((d * N : ℕ) : ℤ) ≤ m →
      vacuumMode m v ∈ completedOrderLeftIdeal Φ hΦ hΦs a N := by simp [S]
  refine hS.1 (vacuumDegreePiece_induction Φ hΦ hΦs a S (hS.2 fun m hm ↦ ?_)
    (fun k d x v _ hv ↦ hS.2 fun m hm ↦ ?_) d hv) m hm
  · rw [vacuumMode_vacuum, ite_eq_right (by omega)]
    exact zero_mem _
  · rw [hS] at hv
    push_cast at hv hm
    have hkN : (k : ℤ) ≤ k * N ∨ N = 0 := by
      rcases Nat.eq_zero_or_pos N with h | h
      · exact .inr h
      · exact .inl (by exact_mod_cast Nat.le_mul_of_pos_right k h)
    have hdeg : (d * N : ℤ) + k * N + N ≤ m := by linarith
    have h0 : (0 : ℤ) ≤ k * N := by positivity
    have h := vacuumMode_ncoeff_currentField_sub_sum_mem x v (-(k : ℤ) - 1) m le_rfl
      fun i _ ↦ hv _ (by omega)
    rw [ncoeff_currentField, envelopingAction_apply] at h
    refine (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ fun i hi ↦ ?_)).1 h
    have hi := Finset.mem_range.1 hi
    refine zsmul_mem (zsmul_mem (sub_mem (Submodule.smul_mem _ _ (hv _ (by omega))) ?_) _) _
    rw [Units.smul_def]
    exact zsmul_mem (mul_toCompletedEnveloping_envelopingι_mem_completedOrderLeftIdeal
      (single_tmul_mem_orderSubmodule K L (Int.natCast_nonneg i) 1 x) (hv _ (by omega))) _

/-! ### Symbols in the quotients `U / I_N` -/

variable (Φ hΦ hΦs a) in
/-- The action of `U(ĝ)` on `Û / ker (Û → U / I_N)`. -/
private abbrev quotientAction (N : ℕ) :
    UniversalEnvelopingAlgebra K E →ₐ[K] Module.End K (Û ⧸ I[N]) :=
  (Algebra.lsmul K K (Û ⧸ I[N])).comp
    ((toCompletedEnveloping Φ hΦ hΦs a).comp (CentralQuotient.mk (centralElement c) a))

/-- The element `x` of `Û` has the symbol `G` in degree `n` in the quotient `U / I_N`, where symbols
are read as functions on arcs. -/
private def HasModeSymbol (N n : ℕ) (x : Û) (G : 𝒜) : Prop :=
  (B N).HasSymbol (quotientAction Φ hΦ hΦs a N) (Submodule.Quotient.mk 1) n
    (Submodule.Quotient.mk x) ((orderExtensionArcEquiv Φ hΦ hΦs N).symm G)

variable {N n : ℕ} {x y : CompletedEnveloping Φ hΦ hΦs a}
  {G H : ArcAlgebra K (SymmetricAlgebra K L)}

/-- Characterization by representatives in `U(ĝ)`. -/
private theorem hasModeSymbol_iff : HasModeSymbol N n x G ↔ ∃ w : pbwFiltration K E n,
    x - toCompletedEnveloping Φ hΦ hΦs a (CentralQuotient.mk (centralElement c) a w) ∈ I[N] ∧
      orderExtensionArcEquiv Φ hΦ hΦs N
        (SymmetricAlgebra.map K (B N).toSubmodule.mkQ (pbwSymbol K E n w)) = G := by
  simp only [HasModeSymbol, LieSubalgebra.hasSymbol_iff, AlgHom.comp_apply, Algebra.lsmul_coe,
    AlgEquiv.eq_symm_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    eq_comm (b := (Submodule.Quotient.mk x : Û ⧸ I[N])), Submodule.Quotient.eq]

namespace HasModeSymbol

private theorem add (h : HasModeSymbol N n x G) (h' : HasModeSymbol N n y H) :
    HasModeSymbol N n (x + y) (G + H) := by
  rw [HasModeSymbol] at h h' ⊢
  rw [map_add, Submodule.Quotient.mk_add]
  exact LieSubalgebra.HasSymbol.add h h'

private theorem smul (r : K) (h : HasModeSymbol N n x G) : HasModeSymbol N n (r • x) (r • G) := by
  rw [HasModeSymbol] at h ⊢
  rw [map_smul, Submodule.Quotient.mk_smul]
  exact LieSubalgebra.HasSymbol.smul r h

private theorem zsmul (r : ℤ) (h : HasModeSymbol N n x G) : HasModeSymbol N n (r • x) (r • G) := by
  simpa only [Int.cast_smul_eq_zsmul] using h.smul (r : K)

private theorem of_mem (h : x ∈ I[N]) : HasModeSymbol N n x 0 := by
  rw [HasModeSymbol, map_zero, (Submodule.Quotient.mk_eq_zero _).2 h]
  exact .zero _ _ _ _

private theorem sum {σ : Type*} (t : Finset σ) {x : σ → Û} {G : σ → 𝒜}
    (h : ∀ i ∈ t, HasModeSymbol N n (x i) (G i)) :
    HasModeSymbol N n (∑ i ∈ t, x i) (∑ i ∈ t, G i) := by
  simp only [HasModeSymbol] at h ⊢
  rw [map_sum, ← Submodule.mkQ_apply _ (∑ i ∈ t, x i), map_sum]
  exact .sum t h

private theorem of_lt {k : ℕ} (h : HasModeSymbol N k x G) (hk : k < n) : HasModeSymbol N n x 0 := by
  rw [HasModeSymbol] at h ⊢
  rw [map_zero]
  exact LieSubalgebra.HasSymbol.of_lt h hk

/-- The symbol of the class of `x tʲ` in `U / I_N`: the coefficient of `t⁻ʲ⁻¹` in `t⁻ᴺ x(t)`. -/
private theorem symbol_mode (N : ℕ) (x : L) (j : ℤ) :
    orderExtensionArcEquiv Φ hΦ hΦs N (SymmetricAlgebra.ι K _ ((B N).toSubmodule.mkQ
      (ofProd c (HahnSeries.single j (1 : K) ⊗ₜ[K] x, 0)))) =
        (ArcAlgebra.poleArc K L N (SymmetricAlgebra.ι K L x)).coeff (-j - 1) := by
  rw [ArcAlgebra.coeff_poleArc_ι]
  split_ifs with h
  · rw [orderExtensionArcEquiv_ι_mkQ Φ hΦ hΦs (by omega)]
    congr 2
    omega
  · have hmem : (B N).toSubmodule.mkQ (ofProd c (HahnSeries.single j (1 : K) ⊗ₜ[K] x, 0)) = 0 := by
      simpa using single_tmul_mem_orderSubmodule K L (N := N) (by omega) 1 x
    rw [hmem, map_zero, map_zero]

/-- Left multiplication by a mode multiplies symbols by the symbol of the mode. -/
private theorem mode_mul (h : HasModeSymbol N n y G) (x : L) (j : ℤ) :
    HasModeSymbol N (n + 1) (ι[x, j] * y)
      ((ArcAlgebra.poleArc K L N (SymmetricAlgebra.ι K L x)).coeff (-j - 1) * G) := by
  have h := LieSubalgebra.HasSymbol.ι_apply (ofProd c (HahnSeries.single j (1 : K) ⊗ₜ[K] x, 0)) h
  rw [HasModeSymbol, map_mul, ← symbol_mode (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs),
    AlgEquiv.symm_apply_apply, add_comm n]
  simpa only [AlgHom.comp_apply, Algebra.lsmul_coe, ← Submodule.Quotient.mk_smul, smul_eq_mul,
    ← CentralQuotient.ι_apply, ← envelopingι_apply] using h

/-- Right multiplication by a mode of nonnegative order preserves the kernel of `Û → U / I_N`, and
multiplies symbols by the symbol of the mode. -/
private theorem mul_mode (h : HasModeSymbol N n y G) (x : L) (j : ℕ) :
    HasModeSymbol N (n + 1) (y * ι[x, (j : ℤ)])
      (G * (ArcAlgebra.poleArc K L N (SymmetricAlgebra.ι K L x)).coeff (-(j : ℤ) - 1)) := by
  obtain ⟨w, hw, rfl⟩ := hasModeSymbol_iff.1 h
  refine hasModeSymbol_iff.2 ⟨⟨_, mul_mem_pbwFiltration K E w.property (ι_mem_pbwFiltration_one K E
    (ofProd c (HahnSeries.single (j : ℤ) (1 : K) ⊗ₜ[K] x, 0)))⟩, ?_, ?_⟩
  · rw [map_mul, map_mul, ← CentralQuotient.ι_apply, ← envelopingι_apply, ← sub_mul]
    exact mul_toCompletedEnveloping_envelopingι_mem_completedOrderLeftIdeal
      (single_tmul_mem_orderSubmodule K L (Int.natCast_nonneg j) 1 x) hw
  · rw [pbwSymbol_mul_ι, map_mul, map_mul, SymmetricAlgebra.map_apply_ι, symbol_mode]

end HasModeSymbol

local notation "J" => currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs a)
    (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))

/-- **Creation operators on fields.** If the symbol of the field of `v` is `S(t)`, then the symbol
of the field of `x₋ₖ₋₁ v` is `D⁽ᵏ⁾(x(t)) S(t)`, where `x(t)` is the symbol of the current of `x`. -/
private theorem HasModeSymbol.ncoeff_currentField {v : VacuumModule Φ hΦ hΦs a} {S : 𝒜⸨X⸩}
    (h : ∀ m : ℤ, HasModeSymbol N n (vacuumMode m v) (S.coeff (-m - 1))) (x : L) (k : ℕ) (m : ℤ) :
    HasModeSymbol N (n + 1) (vacuumMode m (((J x)[[-(k : ℤ) - 1]]) v))
      ((LaurentSeries.hasseDeriv K k (ArcAlgebra.poleArc K L N (SymmetricAlgebra.ι K L x)) *
        S).coeff (-m - 1)) := by
  -- a common cutoff for the modes of `v` and their symbols
  obtain ⟨M, hNM, hv, hS⟩ : ∃ M : ℕ, N ≤ M ∧
      (∀ i : ℕ, M ≤ i → vacuumMode (m + i) v ∈ I[N]) ∧
        ∀ i : ℕ, M ≤ i → S.coeff (-m - 1 - i) = 0 := by
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 <| (tendsto_vacuumMode_atTop v).eventually <|
      (hasBasis_nhds_zero_completedOrderLeftIdeal Φ hΦ hΦs a).mem_of_mem (i := N) trivial
    refine ⟨N + (M - m).toNat + (-m - S.order).toNat, by omega, fun i hi ↦ hM _ (by omega),
      fun i hi ↦ HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩
  have hx (i : ℕ) (hi : M ≤ i) :
      (ArcAlgebra.poleArc K L N (SymmetricAlgebra.ι K L x)).coeff (-1 - i) = 0 := by
    rw [ArcAlgebra.coeff_poleArc_ι, ite_eq_right (by omega)]
  rw [LaurentSeries.coeff_hasseDeriv_mul_eq_sum k hx hS]
  have hsum := vacuumMode_ncoeff_currentField_sub_sum_mem x v (-(k : ℤ) - 1) m hNM hv
  rw [← sub_add_cancel (vacuumMode m _), ← zero_add (∑ i ∈ _, _)]
  refine (HasModeSymbol.of_mem hsum).add (.sum _ fun i _ ↦ ?_)
  convert (((h (m + i)).mode_mul x (-(k : ℤ) - 1 - i)).add
    (((h (-(k : ℤ) - 1 + m - i)).mul_mode x i).zsmul ((-1) ^ k))).zsmul ((k + i).choose k) using 1
  · have hsign : Int.negOnePow (-(k : ℤ) - 1) = -((k : ℤ).negOnePow) := by
      rw [← neg_add', Int.negOnePow_neg, Int.negOnePow_succ]
    rw [smul_smul, TauCeti.Ring.neg_one_pow_mul_choose_neg_natCast_sub_one (R := ℤ) k i,
      ← Nat.choose_symm_add, hsign, Units.neg_smul, sub_neg_eq_add, natCast_zsmul,
      Units.smul_def, Int.coe_negOnePow_natCast]
    rw [natCast_zsmul]
  · have h₁ : -(-(k : ℤ) - 1 - i) - 1 = k + i := by ring
    have h₂ : -(m + i) - 1 = -m - 1 - i := by ring
    have h₃ : -(-(k : ℤ) - 1 + m - i) - 1 = -m - 1 + k + 1 + i := by ring
    have h₄ : -(i : ℤ) - 1 = -1 - i := by ring
    rw [h₁, h₂, h₃, h₄, mul_comm (S.coeff _), natCast_zsmul, zsmul_eq_mul]
    simp

/-! ### Symbols of fields -/

/-- The state `v` has the symbol `G` in degree `n`, and its field has the expected symbol in
`U / I_N`. -/
private def HasFieldSymbol (N n : ℕ) (v : VacuumModule Φ hΦ hΦs a) (G : 𝒜) : Prop :=
  HasVacuumSymbol Φ hΦ hΦs a n v G ∧ ∀ m : ℤ, HasModeSymbol N n (vacuumMode m v)
    ((ArcAlgebra.laurentLift (ArcAlgebra.poleArc K L N) G).coeff (-m - 1))

namespace HasFieldSymbol

variable {v v' : VacuumModule Φ hΦ hΦs a}

private theorem add (h : HasFieldSymbol N n v G) (h' : HasFieldSymbol N n v' H) :
    HasFieldSymbol N n (v + v') (G + H) :=
  ⟨h.1.add h'.1, fun m ↦ by
    simpa only [map_add, HahnSeries.coeff_add] using (h.2 m).add (h'.2 m)⟩

private theorem smul (r : K) (h : HasFieldSymbol N n v G) : HasFieldSymbol N n (r • v) (r • G) :=
  ⟨h.1.smul r, fun m ↦ by
    simpa only [map_smul, HahnSeries.coeff_smul] using (h.2 m).smul r⟩

private theorem of_lt {k : ℕ} (h : HasFieldSymbol N k v G) (hk : k < n) :
    HasFieldSymbol N n v 0 :=
  ⟨h.1.of_lt hk, fun m ↦ by simpa using (h.2 m).of_lt hk⟩

private theorem vacuum : HasFieldSymbol N 0 (vacuum Φ hΦ hΦs a) 1 := by
  refine ⟨.vacuum Φ hΦ hΦs a, fun m ↦ ?_⟩
  rw [vacuumMode_vacuum, map_one, HahnSeries.coeff_one]
  split_ifs with h₁ h₂ h₂
  · rw [HasModeSymbol, map_one]
    exact .one _ _ _
  · omega
  · omega
  · exact .of_mem (zero_mem _)

/-- A creation operator `x tᵐ`, `m < 0`. -/
private theorem creation (h : HasFieldSymbol N n v G) (x : L) {m : ℤ} (hm : m < 0) :
    HasFieldSymbol N (n + 1) (envelopingι c a (HahnSeries.single m (1 : K) ⊗ₜ[K] x) • v)
      (jetCoord K ⊤ (SymmetricAlgebra.ι K L x) (-1 - m).toNat * G) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) - 1 := ⟨(-1 - m).toNat, by omega⟩
  refine ⟨add_comm 1 n ▸ h.1.envelopingι_smul x hm, fun j ↦ ?_⟩
  have hk : (-1 - (-(k : ℤ) - 1)).toNat = k := by omega
  simpa only [hk, map_mul, ArcAlgebra.laurentLift_jetCoord, ncoeff_currentField,
    envelopingAction_apply] using HasModeSymbol.ncoeff_currentField h.2 x k j

/-- An element of `ĝ` acting on a state of filtration degree `n`. -/
private theorem exists_ι_smul
    (ih : ∀ {v : VacuumModule Φ hΦ hΦs a} {G : 𝒜}, HasVacuumSymbol Φ hΦ hΦs a n v G →
      HasFieldSymbol N n v G) (h : HasVacuumSymbol Φ hΦ hΦs a n v G) (e : E) :
    ∃ H, HasFieldSymbol N (n + 1)
      (CentralQuotient.mk (centralElement c) a (UniversalEnvelopingAlgebra.ι K e) • v) H := by
  -- write `e` as the sum of a negative current and an element of `L⟦t⟧ ⊕ K`
  obtain ⟨e, he, b, hb, rfl⟩ := Submodule.mem_sup.1 <|
    (isCompl_map_truncSubmodule_orderExtensionLieSubalgebra Φ hΦ hΦs 0).sup_eq_top.ge
      (Submodule.mem_top (x := e))
  rw [map_add, map_add, add_smul]
  suffices h₁ : ∃ H, HasFieldSymbol N (n + 1)
      (CentralQuotient.mk (centralElement c) a (UniversalEnvelopingAlgebra.ι K e) • v) H by
    obtain ⟨H, h₁⟩ := h₁
    -- the symbol of `b v` in degree `n + 1` vanishes, so `b v` has a symbol in degree `n`
    have h₂ := h.mk_smul ⟨_, ι_mem_pbwFiltration_one K E b⟩
    rw [pbwSymbol_ι, SymmetricAlgebra.map_apply_ι, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 hb, map_zero, map_zero, zero_mul, add_comm 1 n,
      hasVacuumSymbol_add_one_zero_iff] at h₂
    obtain ⟨H', h₂⟩ := h₂
    exact ⟨_, h₁.add ((ih h₂).of_lt n.lt_succ_self)⟩
  obtain ⟨u, hu, rfl⟩ := he
  rw [SetLike.mem_coe, truncSubmodule_def] at hu
  induction hu using Submodule.span_induction with
  | zero =>
    exact ⟨_, by simpa only [map_zero, zero_smul] using ((ih h).of_lt n.lt_succ_self).smul 0⟩
  | add x y _ _ hx hy =>
    obtain ⟨H₁, hx⟩ := hx
    obtain ⟨H₂, hy⟩ := hy
    exact ⟨_, by simpa only [map_add, add_smul] using hx.add hy⟩
  | smul r x _ hx =>
    obtain ⟨H, hx⟩ := hx
    exact ⟨_, by simpa only [map_smul, smul_assoc] using hx.smul r⟩
  | mem u hu =>
    obtain ⟨m, hm, x, rfl⟩ := hu
    refine ⟨jetCoord K ⊤ (SymmetricAlgebra.ι K L x) (-1 - m).toNat * G, ?_⟩
    simpa only [envelopingι_apply, CentralQuotient.ι_apply, LinearMap.comp_apply,
      LinearMap.inl_apply, LinearEquiv.coe_toLinearMap, coe_ofProdLinearEquiv] using
      (ih h).creation x (by simpa using hm)

/-- Symbols are unique, so it is enough to find some symbol for each state of degree `n`. -/
private theorem of_forall_exists (hn : ∀ u ∈ pbwFiltration K E n, ∃ G, HasFieldSymbol N n
      (CentralQuotient.mk (centralElement c) a u • CurrentAlgebra.vacuum Φ hΦ hΦs a) G)
    (h : HasVacuumSymbol Φ hΦ hΦs a n v G) : HasFieldSymbol N n v G := by
  obtain ⟨w, rfl, -⟩ := hasVacuumSymbol_iff.1 h
  obtain ⟨G', h'⟩ := hn w w.property
  exact h.unique h'.1 ▸ h'

/-- The induction on the filtration degree. -/
private theorem exists_of_mem_pbwFiltration (N n : ℕ) : ∀ u ∈ pbwFiltration K E n,
    ∃ G, HasFieldSymbol N n
      (CentralQuotient.mk (centralElement c) a u • CurrentAlgebra.vacuum Φ hΦ hΦs a) G := by
  induction n with
  | zero =>
    intro u hu
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 ((pbwFiltration_zero K E).le hu)
    exact ⟨r • 1, by simpa only [AlgHom.commutes, algebraMap_smul] using vacuum.smul r⟩
  | succ n ih =>
    intro u hu
    rw [pbwFiltration_succ_eq_sup] at hu
    obtain ⟨u₀, h₀, u₁, h₁, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨G₀, h₀⟩ := ih u₀ h₀
    suffices h : ∃ G, HasFieldSymbol N (n + 1)
        (CentralQuotient.mk (centralElement c) a u₁ • CurrentAlgebra.vacuum Φ hΦ hΦs a) G by
      obtain ⟨G, h⟩ := h
      exact ⟨_, by simpa only [map_add, add_smul] using (h₀.of_lt n.lt_succ_self).add h⟩
    rw [pow_succ'] at h₁
    clear hu
    induction h₁ using Submodule.mul_induction_on' with
    | mem_mul_mem e he u hu =>
      obtain ⟨e, rfl⟩ := he
      have hu' : u ∈ pbwFiltration K E n :=
        (le_iSup_of_le ⟨n, le_rfl⟩ le_rfl).trans (pbwFiltration_eq_iSup_pow K E n).ge hu
      obtain ⟨G, h⟩ := ih u hu'
      rw [map_mul, mul_smul]
      exact exists_ι_smul (of_forall_exists ih) h.1 e
    | add u _ u' _ hu hu' =>
      obtain ⟨G, hu⟩ := hu
      obtain ⟨G', hu'⟩ := hu'
      exact ⟨_, by simpa only [map_add, add_smul] using hu.add hu'⟩

end HasFieldSymbol

/-- **The symbols of the modes of a state.** Let the state `v` have the symbol `G` in degree `n`. In
`U / I_N` the mode `v₍ₘ₎` is represented by an element of `U(ĝ)` of filtration degree `n`, whose
symbol is the coefficient of `t⁻ᵐ⁻¹` in the value of `G` along the universal arc with a pole of
order `N`. -/
theorem HasVacuumSymbol.exists_symbol_vacuumMode {v : VacuumModule Φ hΦ hΦs a}
    (h : HasVacuumSymbol Φ hΦ hΦs a n v G) (N : ℕ) (m : ℤ) : ∃ w : pbwFiltration K E n,
      vacuumMode m v - toCompletedEnveloping Φ hΦ hΦs a
          (CentralQuotient.mk (centralElement c) a w) ∈ completedOrderLeftIdeal Φ hΦ hΦs a N ∧
        orderExtensionArcEquiv Φ hΦ hΦs N
            (SymmetricAlgebra.map K (B N).toSubmodule.mkQ (pbwSymbol K E n w)) =
          (ArcAlgebra.laurentLift (ArcAlgebra.poleArc K L N) G).coeff (-m - 1) :=
  hasModeSymbol_iff.1
    ((HasFieldSymbol.of_forall_exists (HasFieldSymbol.exists_of_mem_pbwFiltration N n) h).2 m)

/-- **The symbols of the modes for a function at the origin.** Let the state `v` have in degree `n`
the symbol `P(A(0))`, for `P` in `S(L)`. For `m < n N` the mode `v₍ₘ₎` is represented in `U / I_N`
by an element of `U(ĝ)` of filtration degree `n`, whose symbol is the jet coordinate
`P⁽ⁿᴺ⁻¹⁻ᵐ⁾`. -/
theorem HasVacuumSymbol.exists_symbol_vacuumMode_of_jetCoord {v : VacuumModule Φ hΦ hΦs a}
    {P : SymmetricAlgebra K L} (h : HasVacuumSymbol Φ hΦ hΦs a n v (jetCoord K ⊤ P 0))
    {N : ℕ} {m : ℤ} (hm : m < n * N) : ∃ w : pbwFiltration K E n,
      vacuumMode m v - toCompletedEnveloping Φ hΦ hΦs a
          (CentralQuotient.mk (centralElement c) a w) ∈ completedOrderLeftIdeal Φ hΦ hΦs a N ∧
        orderExtensionArcEquiv Φ hΦ hΦs N
            (SymmetricAlgebra.map K (B N).toSubmodule.mkQ (pbwSymbol K E n w)) =
          jetCoord K ⊤ P (n * N - 1 - m).toNat := by
  obtain ⟨w, hw, hs⟩ := h.exists_symbol_vacuumMode N m
  refine ⟨w, hw, hs.trans ?_⟩
  rw [ArcAlgebra.laurentLift_jetCoord_zero, ArcAlgebra.coeff_poleArc_of_mem_homogeneousSubmodule
    h.mem_homogeneousSubmodule_of_jetCoord, ite_eq_left (by omega)]
  congr 2
  ring

end TauCeti.CurrentAlgebra
