/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.OrderQuotient.Arc
public import TauCeti.Algebra.Lie.Current.Vacuum.Center
public import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.Symbol
public import TauCeti.RingTheory.DifferentialPolynomial.Basic

/-!
# Symbols of states of the vacuum module and the center of the affine vertex algebra

Let `V` be the vacuum module of the residue central extension `ĝ` of an invariant symmetric form on
a Lie algebra `L` over a field `K`, at the central value `a`. The Poincaré--Birkhoff--Witt
filtration of `U(ĝ)` induces a filtration on `V`, whose associated graded is the symmetric algebra
of `L((t)) / L[[t]]`, that is, the arc algebra of `S(L)`: the algebra of functions on `L*⟦u⟧`. So a
state of filtration degree `n` has a symbol, a function on arcs
(`TauCeti.CurrentAlgebra.HasVacuumSymbol`). The symbol of `x¹₋ₖ₁₋₁ ⋯ xʳ₋ₖᵣ₋₁|0⟩` in degree `r` is
the product of the jet coordinates `xⁱ⁽ᵏⁱ⁾`.

On symbols, translation acts by the canonical derivation `∂` of the arc algebra, and the action
`v ↦ z₍₋₁₎ v` of a central state `z` acts by multiplication. The center of the affine vertex algebra
consists of the `L[[t]]`-invariant states, so the symbols of central states are functions on arcs
invariant under the formal currents `L⟦u⟧`. Two conclusions follow, for central states `zᵢ` with
symbols `Gᵢ`.

* If the functions `∂ᵏ Gᵢ` are algebraically independent, then the `zᵢ` generate a free commutative
  differential algebra (`TauCeti.CurrentAlgebra.lift_centerDerivation_injective`).
* If the `∂ᵏ Gᵢ` generate the algebra of invariant functions on arcs, then the `zᵢ` generate the
  center as a differential algebra (`TauCeti.CurrentAlgebra.lift_centerDerivation_surjective`).

Symbols are defined over every field. The statements on the vertex algebra need characteristic zero;
its center is a commutative algebra for the product `u₍₋₁₎ v`.

## Main definitions

* `TauCeti.CurrentAlgebra.HasVacuumSymbol`: the state `v` has the symbol `G` in degree `n`.

## Main results

* `TauCeti.CurrentAlgebra.HasVacuumSymbol.unique`: uniqueness of symbols.
* `TauCeti.CurrentAlgebra.hasVacuumSymbol_add_one_zero_iff`: the symbol in degree `n + 1` vanishes
  exactly when there is a symbol in degree `n`.
* `TauCeti.CurrentAlgebra.HasVacuumSymbol.mk_smul`,
  `TauCeti.CurrentAlgebra.HasVacuumSymbol.envelopingι_smul`: symbols multiply along the action of
  `U(ĝ)`, in particular of creation operators.
* `TauCeti.CurrentAlgebra.HasVacuumSymbol.translation`: symbols and translation.
* `TauCeti.CurrentAlgebra.HasVacuumSymbol.centerToEnd`,
  `TauCeti.CurrentAlgebra.HasVacuumSymbol.aeval`: symbols and the action of the center, and symbols
  of polynomials in central states.
* `TauCeti.CurrentAlgebra.HasVacuumSymbol.mem_currentInvariants`: symbols of central states are
  invariant.
* `TauCeti.CurrentAlgebra.lift_centerDerivation_injective`,
  `TauCeti.CurrentAlgebra.lift_centerDerivation_surjective`: freeness and generation of the center.
* `TauCeti.CurrentAlgebra.lift_centerDerivation_injective_of_jetCoord`,
  `TauCeti.CurrentAlgebra.lift_centerDerivation_surjective_of_jetCoord`: the same for symbols which
  come from functions on `L*`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §3.3 and
  §3.4, for the center of the affine vertex algebra and the comparison of its associated graded with
  the invariant functions on arcs.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι envelopingι_apply)

attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

open HasseSchmidtAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
variable (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

local notation "c" => twoCocycleOfBilinear K L Φ hΦ hΦs
local notation "E" => LieAlgebra.ofTwoCocycle c
local notation "B" => orderExtensionLieSubalgebra Φ hΦ hΦs
local notation "V" => VacuumModule Φ hΦ hΦs a
local notation "𝒜" => ArcAlgebra K (SymmetricAlgebra K L)

/-- The action of `U(ĝ)` on the vacuum module, through its quotient `U(ĝ) / (ι K - a)`. -/
private abbrev vacuumAction : UniversalEnvelopingAlgebra K E →ₐ[K] Module.End K V :=
  (Algebra.lsmul K K V).comp (CentralQuotient.mk (centralElement c) a)

/-- **Symbols of states.** The state `v` of the vacuum module *has the symbol* `G` in degree `n` if
`v = w|0⟩` for an element `w` of `U(ĝ)` of filtration degree `n` whose symbol, read as a function on
the arcs of `L*`, is `G`. The symbol in degree `n` is unique
(`TauCeti.CurrentAlgebra.HasVacuumSymbol.unique`), and it is zero if `v` has a smaller filtration
degree (`TauCeti.CurrentAlgebra.HasVacuumSymbol.of_lt`). -/
def HasVacuumSymbol (n : ℕ) (v : V) (G : 𝒜) : Prop :=
  (B 0).HasSymbol (vacuumAction Φ hΦ hΦs a) (vacuum Φ hΦ hΦs a) n v
    ((orderExtensionArcEquiv Φ hΦ hΦs 0).symm G)

variable {Φ hΦ hΦs a}
variable {n : ℕ} {v v' : VacuumModule Φ hΦ hΦs a} {G G' : ArcAlgebra K (SymmetricAlgebra K L)}

/-- Characterization of symbols by representatives in `U(ĝ)`. -/
theorem hasVacuumSymbol_iff : HasVacuumSymbol Φ hΦ hΦs a n v G ↔
    ∃ w : pbwFiltration K E n,
      CentralQuotient.mk (centralElement c) a w • vacuum Φ hΦ hΦs a = v ∧
        orderExtensionArcEquiv Φ hΦ hΦs 0
          (SymmetricAlgebra.map K (B 0).toSubmodule.mkQ (pbwSymbol K E n w)) = G := by
  simp only [HasVacuumSymbol, LieSubalgebra.hasSymbol_iff, AlgHom.comp_apply, Algebra.lsmul_coe,
    AlgEquiv.eq_symm_apply]

private theorem vacuumAction_apply (u : UniversalEnvelopingAlgebra K E) (v : V) :
    vacuumAction Φ hΦ hΦs a u v = CentralQuotient.mk (centralElement c) a u • v := by
  rw [AlgHom.comp_apply, Algebra.lsmul_coe]

/-- The annihilator of the vacuum in `U(ĝ)` is the left ideal defining the induced module. -/
private theorem vacuumAction_vacuum_eq_zero_iff (u : UniversalEnvelopingAlgebra K E) :
    vacuumAction Φ hΦ hΦs a u (vacuum Φ hΦ hΦs a) = 0 ↔
      u ∈ Submodule.span (UniversalEnvelopingAlgebra K E) (Set.range fun x : B 0 ↦
        UniversalEnvelopingAlgebra.ι K (x : E) -
          algebraMap K (UniversalEnvelopingAlgebra K E) (orderCharacter Φ hΦ hΦs a 0 x)) := by
  rw [vacuumAction_apply, smul_vacuum_eq_zero_iff, ← mk_mem_orderLeftIdeal_iff Φ hΦ hΦs a,
    Nat.cast_zero]

private theorem commute_vacuumAction_centerToEnd [CharZero K] (u : UniversalEnvelopingAlgebra K E)
    (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    Commute (vacuumAction Φ hΦ hΦs a u)
      ((vacuumFormalVertexAxioms Φ hΦ hΦs a).centerToEnd z) :=
  (commute_iff_eq _ _).2 <| LinearMap.ext fun v ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, vacuumAction_apply, vacuumAction_apply,
      centerToEnd_smul]

/-- Every state has a symbol in some degree. -/
theorem exists_hasVacuumSymbol (v : V) : ∃ n G, HasVacuumSymbol Φ hΦ hΦs a n v G := by
  obtain ⟨u, rfl⟩ := exists_smul_vacuum_eq v
  obtain ⟨u, rfl⟩ := CentralQuotient.mk_surjective (centralElement c) a u
  obtain ⟨n, hn⟩ := exists_mem_pbwFiltration K E u
  exact ⟨n, _, hasVacuumSymbol_iff.2 ⟨⟨u, hn⟩, rfl, rfl⟩⟩

/-- Only the zero state has the symbol `0` in degree `0`. -/
@[simp]
theorem hasVacuumSymbol_zero_zero_iff : HasVacuumSymbol Φ hΦ hΦs a 0 v 0 ↔ v = 0 := by
  rw [HasVacuumSymbol, map_zero, LieSubalgebra.hasSymbol_zero_zero_iff]

/-- **Vanishing of symbols.** A state has the symbol `0` in degree `n + 1` exactly when it has a
symbol in degree `n`. -/
theorem hasVacuumSymbol_add_one_zero_iff :
    HasVacuumSymbol Φ hΦ hΦs a (n + 1) v 0 ↔ ∃ G, HasVacuumSymbol Φ hΦ hΦs a n v G := by
  simp only [HasVacuumSymbol]
  rw [map_zero, (orderCharacter Φ hΦ hΦs a 0).hasSymbol_add_one_zero_iff
    fun u ↦ (vacuumAction_vacuum_eq_zero_iff u).2,
    (orderExtensionArcEquiv Φ hΦ hΦs 0).symm.surjective.exists]

namespace HasVacuumSymbol

variable (Φ hΦ hΦs a) in
/-- The vacuum has the symbol `1`. -/
theorem vacuum : HasVacuumSymbol Φ hΦ hΦs a 0 (vacuum Φ hΦ hΦs a) 1 := by
  rw [HasVacuumSymbol, map_one]
  exact .one _ _ _

variable (Φ hΦ hΦs a n) in
/-- The zero state has the symbol `0` in every degree. -/
theorem zero : HasVacuumSymbol Φ hΦ hΦs a n 0 0 := by
  rw [HasVacuumSymbol, map_zero]
  exact .zero _ _ _ _

/-- Symbols in a fixed degree add. -/
theorem add (h : HasVacuumSymbol Φ hΦ hΦs a n v G) (h' : HasVacuumSymbol Φ hΦ hΦs a n v' G') :
    HasVacuumSymbol Φ hΦ hΦs a n (v + v') (G + G') := by
  rw [HasVacuumSymbol] at h h' ⊢
  rw [map_add]
  exact h.add h'

/-- Symbols in a fixed degree are compatible with scalars. -/
theorem smul (r : K) (h : HasVacuumSymbol Φ hΦ hΦs a n v G) :
    HasVacuumSymbol Φ hΦ hΦs a n (r • v) (r • G) := by
  rw [HasVacuumSymbol] at h ⊢
  rw [map_smul]
  exact h.smul r

/-- Symbols in a fixed degree are compatible with negation. -/
theorem neg (h : HasVacuumSymbol Φ hΦ hΦs a n v G) :
    HasVacuumSymbol Φ hΦ hΦs a n (-v) (-G) := by
  rw [HasVacuumSymbol] at h ⊢
  rw [map_neg]
  exact h.neg

/-- Symbols in a fixed degree subtract. -/
theorem sub (h : HasVacuumSymbol Φ hΦ hΦs a n v G) (h' : HasVacuumSymbol Φ hΦ hΦs a n v' G') :
    HasVacuumSymbol Φ hΦ hΦs a n (v - v') (G - G') := by
  rw [HasVacuumSymbol] at h h' ⊢
  rw [map_sub]
  exact h.sub h'

/-- In larger degrees the symbol is zero. -/
theorem of_lt {k : ℕ} (h : HasVacuumSymbol Φ hΦ hΦs a k v G) (hk : k < n) :
    HasVacuumSymbol Φ hΦ hΦs a n v 0 := by
  rw [HasVacuumSymbol] at h ⊢
  rw [map_zero]
  exact h.of_lt hk

/-- **Uniqueness.** A state has at most one symbol in each degree. -/
theorem unique (h : HasVacuumSymbol Φ hΦ hΦs a n v G) (h' : HasVacuumSymbol Φ hΦ hΦs a n v G') :
    G = G' := by
  rw [HasVacuumSymbol] at h h'
  exact (orderExtensionArcEquiv Φ hΦ hΦs 0).symm.injective <|
    (orderCharacter Φ hΦ hΦs a 0).hasSymbol_unique
      (fun u ↦ (vacuumAction_vacuum_eq_zero_iff u).1) h h'

/-- **Translation acts on symbols by the canonical derivation of the arc algebra.** -/
theorem translation (h : HasVacuumSymbol Φ hΦ hΦs a n v G) :
    HasVacuumSymbol Φ hΦ hΦs a n (vacuumTranslation Φ hΦ hΦs a v)
      (ArcAlgebra.differential K _ G) := by
  obtain ⟨w, rfl, rfl⟩ := hasVacuumSymbol_iff.1 h
  refine hasVacuumSymbol_iff.2 ⟨⟨_, envelopingDerivation_mem_pbwFiltration
    (vectorFieldExtensionDerivation Φ hΦ hΦs (-1)) w.property⟩, ?_, ?_⟩
  · rw [vacuumTranslation_def
        (by rw [HahnSeries.orderTop_neg]; exact HahnSeries.zero_le_orderTop_one),
      vacuumVectorField_smul_vacuum, vectorFieldEnvelopingDerivation_mk]
  · rw [pbwSymbol_envelopingDerivation, orderExtensionArcEquiv_vectorFieldExtensionDerivation]

/-- Symbols in a fixed degree are compatible with finite sums. -/
theorem sum {σ : Type*} (t : Finset σ) {v : σ → V} {G : σ → 𝒜}
    (h : ∀ i ∈ t, HasVacuumSymbol Φ hΦ hΦs a n (v i) (G i)) :
    HasVacuumSymbol Φ hΦ hΦs a n (∑ i ∈ t, v i) (∑ i ∈ t, G i) := by
  simp only [HasVacuumSymbol] at h ⊢
  rw [map_sum]
  exact .sum t h

/-- **Symbols multiply along the action of `U(ĝ)`.** An element `w` of filtration degree `k`
multiplies symbols by its own symbol, read as a function on the arcs of `L*`. -/
theorem mk_smul {k : ℕ} (w : pbwFiltration K E k) (h : HasVacuumSymbol Φ hΦ hΦs a n v G) :
    HasVacuumSymbol Φ hΦ hΦs a (k + n) (CentralQuotient.mk (centralElement c) a w • v)
      (orderExtensionArcEquiv Φ hΦ hΦs 0
        (SymmetricAlgebra.map K (B 0).toSubmodule.mkQ (pbwSymbol K E k w)) * G) := by
  rw [HasVacuumSymbol] at h ⊢
  rw [map_mul, AlgEquiv.symm_apply_apply, ← vacuumAction_apply]
  exact h.enveloping_apply w

/-- **Creation operators act on symbols by multiplication.** For `m < 0` the mode `x tᵐ` multiplies
the symbol by the jet coordinate `x⁽⁻¹⁻ᵐ⁾`. -/
theorem envelopingι_smul (h : HasVacuumSymbol Φ hΦ hΦs a n v G) (x : L) {m : ℤ} (hm : m < 0) :
    HasVacuumSymbol Φ hΦ hΦs a (1 + n)
      (envelopingι c a (HahnSeries.single m (1 : K) ⊗ₜ[K] x) • v)
      (jetCoord K ⊤ (SymmetricAlgebra.ι K L x) (-1 - m).toNat * G) := by
  have hx : orderExtensionArcEquiv Φ hΦ hΦs 0 (SymmetricAlgebra.ι K _ ((B 0).toSubmodule.mkQ
      (ofProd c (HahnSeries.single m (1 : K) ⊗ₜ[K] x, 0)))) =
        jetCoord K ⊤ (SymmetricAlgebra.ι K L x) (-1 - m).toNat := by
    rw [orderExtensionArcEquiv_ι_mkQ Φ hΦ hΦs (by simpa using hm)]
    simp
  rw [← hx, envelopingι_apply, CentralQuotient.ι_apply]
  simpa only [pbwSymbol_ι, SymmetricAlgebra.map_apply_ι] using
    h.mk_smul ⟨_, ι_mem_pbwFiltration_one K E _⟩

/-- **Symbols of invariant states are invariant.** If the modes `x tᵏ` with `k ≥ 0` kill a state,
then its symbols are functions on the arcs of `L*` invariant under the formal currents `L⟦u⟧`. -/
theorem mem_currentInvariants_of_forall_envelopingι_smul_eq_zero
    (h : HasVacuumSymbol Φ hΦ hΦs a n v G)
    (hv : ∀ (k : ℕ) (x : L),
      envelopingι c a (HahnSeries.single (k : ℤ) (1 : K) ⊗ₜ[K] x) • v = 0) :
    G ∈ ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) := by
  obtain ⟨w, hw, rfl⟩ := hasVacuumSymbol_iff.1 h
  rw [orderExtensionArcEquiv_mem_currentInvariants_iff]
  intro k x
  have hι (v : V) : vacuumAction Φ hΦ hΦs a (UniversalEnvelopingAlgebra.ι K
      (ofProd c (HahnSeries.single (k : ℤ) (1 : K) ⊗ₜ[K] x, 0))) v =
        envelopingι c a (HahnSeries.single (k : ℤ) (1 : K) ⊗ₜ[K] x) • v := by
    rw [vacuumAction_apply, envelopingι_apply, CentralQuotient.ι_apply]
  -- the mode `x tᵏ` kills the vacuum and the state `v`
  refine (orderCharacter Φ hΦ hΦs a 0).map_mkQ_lieModuleDerivation_pbwSymbol_eq_zero_of_apply_comm
    (fun u ↦ (vacuumAction_vacuum_eq_zero_iff u).1) w ?_
  rw [hι, envelopingι_smul_vacuum
    (single_tmul_mem_orderSubmodule K L (Int.natCast_nonneg k) 1 x), map_zero, hι,
    vacuumAction_apply, hw, hv]

variable [CharZero K]

/-- **Symbols multiply along the action of the center.** For a central state `z`, the symbol of
`z₍₋₁₎ v` is the product of the symbols of `v` and `z`. -/
theorem centerToEnd {k : ℕ} {z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center}
    (hz : HasVacuumSymbol Φ hΦ hΦs a k z G) (h : HasVacuumSymbol Φ hΦ hΦs a n v G') :
    HasVacuumSymbol Φ hΦ hΦs a (n + k) ((vacuumFormalVertexAxioms Φ hΦ hΦs a).centerToEnd z v)
      (G' * G) := by
  rw [HasVacuumSymbol] at hz h ⊢
  rw [map_mul]
  exact h.apply (fun u ↦ commute_vacuumAction_centerToEnd u z) (by rwa [centerToEnd_vacuum])

/-- **Symbols of central states are invariant**: they are functions on the arcs of `L*` which are
invariant under the formal currents `L⟦u⟧`. -/
theorem mem_currentInvariants (h : HasVacuumSymbol Φ hΦ hΦs a n v G)
    (hv : v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    G ∈ ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) :=
  h.mem_currentInvariants_of_forall_envelopingι_smul_eq_zero fun k x ↦
    (mem_center_vacuumFormalVertexAxioms_iff_forall_envelopingι_smul_eq_zero Φ hΦ hΦs a v).1 hv _
      (single_tmul_mem_orderSubmodule K L (Int.natCast_nonneg k) 1 x)

end HasVacuumSymbol

/-! ### The center from symbols -/

section Center

variable [CharZero K]

local notation "∂" => ArcAlgebra.differential K (SymmetricAlgebra K L)

variable {σ : Type*} {d : σ → ℕ} {z : σ → (vacuumFormalVertexAxioms Φ hΦ hΦs a).center}
  {G : σ → ArcAlgebra K (SymmetricAlgebra K L)}

/-- The symbols of a central state, as symbols of its action on the vacuum. -/
private theorem hasSymbol_centerToEnd_vacuum_iff {n : ℕ}
    {z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center} {G : 𝒜} :
    (B 0).HasSymbol (vacuumAction Φ hΦ hΦs a) (vacuum Φ hΦ hΦs a) n
        ((vacuumFormalVertexAxioms Φ hΦ hΦs a).centerToEnd z (vacuum Φ hΦ hΦs a))
        ((orderExtensionArcEquiv Φ hΦ hΦs 0).symm G) ↔ HasVacuumSymbol Φ hΦ hΦs a n z G := by
  rw [HasVacuumSymbol, centerToEnd_vacuum]

/-- **Symbols of polynomials in central states.** Let `z i` be central states with symbols `G i` in
degree `d i`. For a polynomial `p` of weight at most `n`, the central state `p(z)` has as symbol in
degree `n` the value at the `G i` of the component of `p` of weight `n`. -/
theorem HasVacuumSymbol.aeval (hz : ∀ i, HasVacuumSymbol Φ hΦ hΦs a (d i) (z i) (G i))
    (p : MvPolynomial σ K) (hp : ∀ α ∈ p.support, Finsupp.weight d α ≤ n) :
    HasVacuumSymbol Φ hΦ hΦs a n
      (MvPolynomial.aeval z p : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center)
      (MvPolynomial.aeval G (MvPolynomial.weightedHomogeneousComponent d n p)) := by
  have h := LieSubalgebra.HasSymbol.aeval (ρ := vacuumAction Φ hΦ hΦs a)
    commute_vacuumAction_centerToEnd (fun i ↦ hasSymbol_centerToEnd_vacuum_iff.2 (hz i)) p hp
  rw [← hasSymbol_centerToEnd_vacuum_iff, ← AlgEquiv.coe_toAlgHom, MvPolynomial.comp_aeval_apply]
  simpa only [AlgEquiv.coe_toAlgHom] using h

/-- **Independence of central states.** Central states with algebraically independent symbols are
algebraically independent in the center of the affine vertex algebra. -/
theorem algebraicIndependent_of_hasVacuumSymbol
    (hz : ∀ i, HasVacuumSymbol Φ hΦ hΦs a (d i) (z i) (G i)) (hG : AlgebraicIndependent K G) :
    AlgebraicIndependent K z := by
  rw [algebraicIndependent_iff]
  intro p hp
  refine ((orderCharacter Φ hΦ hΦs a 0).aeval_apply_eq_zero_iff_of_algebraicIndependent
    (fun u ↦ (vacuumAction_vacuum_eq_zero_iff u).1) commute_vacuumAction_centerToEnd (d := d)
    (fun i ↦ hasSymbol_centerToEnd_vacuum_iff.2 (hz i))
    (hG.map' (orderExtensionArcEquiv Φ hΦ hΦs 0).symm.injective
      (f := (orderExtensionArcEquiv Φ hΦ hΦs 0).symm.toAlgHom))).1 ?_
  rw [hp, map_zero, LinearMap.zero_apply]

/-- **Generation of the center.** If the symbols of a family of central states generate the
functions on arcs invariant under the formal currents, then the states generate the center of the
affine vertex algebra. -/
theorem adjoin_range_eq_top_of_hasVacuumSymbol
    (hz : ∀ i, HasVacuumSymbol Φ hΦ hΦs a (d i) (z i) (G i))
    (hG : ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) ≤
      Algebra.adjoin K (Set.range G)) :
    Algebra.adjoin K (Set.range z) = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  obtain ⟨u, hu⟩ := exists_smul_vacuum_eq (y : V)
  obtain ⟨u, rfl⟩ := CentralQuotient.mk_surjective (centralElement c) a u
  have key (n : ℕ) (y : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) (s) (hs : (B 0).HasSymbol
      (vacuumAction Φ hΦ hΦs a) (vacuum Φ hΦ hΦs a) n
        ((vacuumFormalVertexAxioms Φ hΦ hΦs a).centerToEnd y (vacuum Φ hΦ hΦs a)) s) :
      s ∈ Algebra.adjoin K (Set.range fun i ↦ (orderExtensionArcEquiv Φ hΦ hΦs 0).symm (G i)) := by
    rw [← (orderExtensionArcEquiv Φ hΦ hΦs 0).symm_apply_apply s,
      hasSymbol_centerToEnd_vacuum_iff] at hs
    have h := (Subalgebra.mem_map (f := (orderExtensionArcEquiv Φ hΦ hΦs 0).symm.toAlgHom)).2
      ⟨_, hG (hs.mem_currentInvariants y.property), rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at h
    simpa [Function.comp_def] using h
  obtain ⟨p, hp⟩ := (orderCharacter Φ hΦ hΦs a 0).exists_apply_eq_aeval_apply_of_forall_mem_adjoin
    (fun u ↦ (vacuumAction_vacuum_eq_zero_iff u).2)
    commute_vacuumAction_centerToEnd (d := d) (fun i ↦ hasSymbol_centerToEnd_vacuum_iff.2 (hz i))
    key y (u := u) (by rw [vacuumAction_apply, hu, centerToEnd_vacuum])
  rw [centerToEnd_vacuum, centerToEnd_vacuum] at hp
  rw [Subtype.ext hp, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

/-- The iterated translate `Tᵏ z` of a central state `z` with symbol `G` has the symbol `∂ᵏ G`. -/
theorem HasVacuumSymbol.iterate_centerDerivation {n : ℕ} {G : 𝒜}
    {z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center}
    (hz : HasVacuumSymbol Φ hΦ hΦs a n z G) (k : ℕ) :
    HasVacuumSymbol Φ hΦ hΦs a n
      ((vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation^[k] z) (∂^[k] G) := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      FormalVertexAxioms.coe_centerDerivation_apply, vacuumFormalVertexAxioms_translation]
    exact ih.translation

/-- **Free differential generators.** Let `zᵢ` be central states with symbols `Gᵢ`. If the
derivatives `∂ᵏ Gᵢ` are algebraically independent functions on arcs, then the `zᵢ` satisfy no
differential polynomial relation in the center of the affine vertex algebra. -/
theorem lift_centerDerivation_injective
    (hz : ∀ i, HasVacuumSymbol Φ hΦ hΦs a (d i) (z i) (G i))
    (hG : AlgebraicIndependent K fun p : σ × ℕ ↦ ∂^[p.2] (G p.1)) :
    Function.Injective (DifferentialPolynomial.lift
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation z) :=
  DifferentialPolynomial.lift_injective_iff.2 <|
    algebraicIndependent_of_hasVacuumSymbol (d := fun p : σ × ℕ ↦ d p.1)
      (fun p ↦ (hz p.1).iterate_centerDerivation p.2) hG

/-- **Differential generators of the center.** Let `zᵢ` be central states with symbols `Gᵢ`. If the
derivatives `∂ᵏ Gᵢ` generate the functions on arcs invariant under the formal currents, then the
center of the affine vertex algebra is generated by the `zᵢ` as a differential algebra. -/
theorem lift_centerDerivation_surjective
    (hz : ∀ i, HasVacuumSymbol Φ hΦ hΦs a (d i) (z i) (G i))
    (hG : ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) ≤
      Algebra.adjoin K (Set.range fun p : σ × ℕ ↦ ∂^[p.2] (G p.1))) :
    Function.Surjective (DifferentialPolynomial.lift
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation z) := by
  rw [← AlgHom.range_eq_top, DifferentialPolynomial.range_lift]
  exact adjoin_range_eq_top_of_hasVacuumSymbol (d := fun p : σ × ℕ ↦ d p.1)
    (fun p ↦ (hz p.1).iterate_centerDerivation p.2) hG

variable {P : σ → SymmetricAlgebra K L}

/-- **Free differential generators from functions on `L*`.** Let `zᵢ` be central states whose
symbols are the functions `Pᵢ(A(0))` on the arcs `A(u) ∈ L*⟦u⟧`, for `Pᵢ ∈ S(L)`. If the
coefficients of the power series `Pᵢ(A(u))` are algebraically independent, then the `zᵢ` satisfy no
differential polynomial relation. -/
theorem lift_centerDerivation_injective_of_jetCoord
    (hz : ∀ i, HasVacuumSymbol Φ hΦ hΦs a (d i) (z i) (jetCoord K ⊤ (P i) 0))
    (hP : AlgebraicIndependent K fun p : σ × ℕ ↦ jetCoord K ⊤ (P p.1) p.2) :
    Function.Injective (DifferentialPolynomial.lift
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation z) :=
  lift_centerDerivation_injective hz (ArcAlgebra.algebraicIndependent_iterate_differential hP)

/-- **Differential generators of the center from functions on `L*`.** Let `zᵢ` be central states
whose symbols are the functions `Pᵢ(A(0))` on the arcs `A(u) ∈ L*⟦u⟧`, for `Pᵢ ∈ S(L)`. If the
coefficients of the power series `Pᵢ(A(u))` generate the functions on arcs invariant under the
formal currents, then the `zᵢ` generate the center as a differential algebra. -/
theorem lift_centerDerivation_surjective_of_jetCoord
    (hz : ∀ i, HasVacuumSymbol Φ hΦ hΦs a (d i) (z i) (jetCoord K ⊤ (P i) 0))
    (hP : ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) ≤
      Algebra.adjoin K (Set.range fun p : σ × ℕ ↦ jetCoord K ⊤ (P p.1) p.2)) :
    Function.Surjective (DifferentialPolynomial.lift
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation z) :=
  lift_centerDerivation_surjective hz
    (hP.trans (ArcAlgebra.adjoin_range_iterate_differential P).ge)

end Center

end TauCeti.CurrentAlgebra
