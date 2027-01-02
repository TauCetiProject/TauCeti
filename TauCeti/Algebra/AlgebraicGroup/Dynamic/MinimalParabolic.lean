/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.AnisotropicModCenter.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.AmongSplit
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Differential
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Basic
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Torus.AnisotropicModCenter.Levi
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Characterization
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Descent
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Noetherian
import TauCeti.Algebra.Lie.Reductive.Parabolic

/-!
# Minimal dynamic parabolic subgroups

Let `G = Spec H` be an affine group over a commutative ring. A cocharacter `l` of `G` over the base
defines the subgroups `P(l)`, `U(l)` and `Z(l)`, with `P(l) = Z(l) ⋉ U(l)`. This file studies the
minimal ones among the subgroups `P(l)`. For a reductive group over a field the parabolic subgroups
are the subgroups `P(l)` (Springer, Lemma 15.1.2; this is not used or proved here), so these are
then the minimal parabolic subgroups. On defining Hopf ideals inclusions are reversed.

Let `G` be reductive over a field `k` of characteristic zero, for instance a number field. Neither
`G` nor a maximal torus of it is assumed to be split. The main results relate minimal `P(l)` to the
maximal split tori of `G`.

* `P(l)` is minimal if and only if `Z(l)` is anisotropic modulo its center: every cocharacter of
  `Z(l)` over `k` is central in `Z(l)`.
* Let `S` be a maximal split torus and `ψ` a cocharacter of `S`. Then `P(ψ)` is minimal if and only
  if `ψ` is regular: `⟨χ, ψ⟩ ≠ 0` for every nontrivial weight `χ` of `S` on `Lie G`. In this case
  `Z(ψ)` is the centralizer of `S`.
* Every minimal `P` is `P(ψ)` for some `S` and `ψ` of this kind, and every `S` occurs.

So a minimal dynamic parabolic subgroup `P₀` has a Levi decomposition `P₀ = M₀ N₀` with
`M₀ = Z_G(S₀)` the centralizer of a maximal split torus, `M₀ = Z(ψ)` and `N₀ = U(ψ)`.

## Outline of the proof

If `P(ψ)` is minimal and `ρ` is a cocharacter of `S`, then `P(N ψ ± ρ)` is contained in `P(ψ)` for
large `N`, so these groups are equal, and a weight orthogonal to `ψ` is orthogonal to `ρ`. Since `S`
has regular cocharacters, `ψ` is regular. This uses only that `G` is smooth and connected. If `ψ` is
regular, then a cocharacter of `Z(ψ) = Z_G(S)` commutes with `S`, and is a cocharacter of `S`
because `S` is maximal. So it is central in `Z(ψ)`.

Now let `Z(l)` be anisotropic modulo its center and let `P(m) ⊆ P(l)`. The limit `m'` of `m` along
`l` is a cocharacter of `Z(l)`, so it is central there, and it is congruent to `m` modulo `U(l)`. An
argument with the Killing form (`TauCeti.LieFiltration.ofEigenspaceAd_layer_zero_eq_of_le`) then
shows that `P(m)` and `P(l)` have the same Lie algebra. They are connected, so they are equal. This
is the step that needs `G` to be reductive: in the group of affine transformations of the line, the
diagonal torus `S` is a maximal split torus and its own centralizer, and of the two cocharacters `ψ`
of `S` which are isomorphisms `𝔾ₘ → S`, both regular, one has `P(ψ) = G` and the other has
`P(ψ) = S`.

## Main declarations

* `TauCeti.HopfIdeal.IsMinimalDynamicParabolic`: the predicate of being minimal among the `P(l)`.
* `TauCeti.HopfIdeal.isMinimalDynamicParabolic_conjugate_iff`: it is invariant under conjugation by
  a rational point.
* `TauCeti.HopfIdeal.exists_isMinimalDynamicParabolic_ge`: every `P(l)` contains a minimal one.
* `TauCeti.HopfIdeal.isMinimalDynamicParabolic_iff_isAnisotropicModCenter_levi`: minimality in terms
  of `Z(l)`.
* `TauCeti.HopfIdeal.IsMaximalSplitTorus.isMinimalDynamicParabolic_cocharacter_iff`: minimality in
  terms of a maximal split torus.
* `TauCeti.HopfIdeal.IsMinimalDynamicParabolic.exists_isMaximalSplitTorus_parabolic_eq` and
  `TauCeti.HopfIdeal.IsMaximalSplitTorus.exists_isMinimalDynamicParabolic_cocharacter`: minimal
  `P(l)` come from maximal split tori, and every maximal split torus gives one.

## References

* A. Borel, J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §4.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§20.4–20.6, 21.11.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §15.1.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.

The arguments with the Killing form and with limits of cocharacters, which replace the conjugacy of
maximal split tori, were written for this file.
-/

public section

open TauCeti.Cocharacter LieAlgebra

namespace TauCeti

universe u v

/-! ### The predicate -/

namespace HopfIdeal

section Ring

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- A Hopf ideal defines a **minimal dynamic parabolic subgroup** if it is the defining ideal of
`P(l)` for a cocharacter `l` of `G` over the base, and it is maximal among these ideals. Hopf ideals
reverse inclusions, so the closed subgroup contains no smaller `P(m)`. -/
def IsMinimalDynamicParabolic (I : HopfIdeal R H) : Prop :=
  Maximal (· ∈ Set.range (parabolicDefiningHopfIdeal (R := R) (H := H))) I

/-- The dynamic parabolic subgroup `P(l)` is minimal exactly when it is equal to every `P(m)` that
it contains. -/
theorem isMinimalDynamicParabolic_parabolicDefiningHopfIdeal_iff
    {l : H →ₐc[R] LaurentPolynomial R} :
    IsMinimalDynamicParabolic (parabolicDefiningHopfIdeal l) ↔
      ∀ m : H →ₐc[R] LaurentPolynomial R,
        parabolicDefiningHopfIdeal l ≤ parabolicDefiningHopfIdeal m →
          parabolicDefiningHopfIdeal m = parabolicDefiningHopfIdeal l := by
  refine ⟨fun h m hm ↦ (h.eq_of_le ⟨m, rfl⟩ hm).symm, fun h ↦ ⟨⟨l, rfl⟩, ?_⟩⟩
  rintro _ ⟨m, rfl⟩ hm
  exact (h m hm).le

namespace IsMinimalDynamicParabolic

variable {I : HopfIdeal R H}

/-- A minimal dynamic parabolic subgroup is `P(l)` for some cocharacter `l`. -/
theorem exists_eq (hI : IsMinimalDynamicParabolic I) :
    ∃ l : H →ₐc[R] LaurentPolynomial R, parabolicDefiningHopfIdeal l = I :=
  hI.prop

/-- A dynamic parabolic subgroup contained in a minimal one is equal to it. -/
theorem eq_of_le (hI : IsMinimalDynamicParabolic I) {m : H →ₐc[R] LaurentPolynomial R}
    (hm : I ≤ parabolicDefiningHopfIdeal m) : parabolicDefiningHopfIdeal m = I :=
  (Maximal.eq_of_le hI ⟨m, rfl⟩ hm).symm

/-- The conjugate of a minimal dynamic parabolic subgroup by a rational point is a minimal dynamic
parabolic subgroup. -/
theorem conjugate (hI : IsMinimalDynamicParabolic I) (g : WithConv (H →ₐ[R] R)) :
    IsMinimalDynamicParabolic (I.conjugate g) := by
  obtain ⟨l, rfl⟩ := hI.exists_eq
  rw [← l.parabolicDefiningHopfIdeal_conjCocharacter,
    isMinimalDynamicParabolic_parabolicDefiningHopfIdeal_iff]
  intro m hm
  rw [l.parabolicDefiningHopfIdeal_conjCocharacter] at hm ⊢
  have h := hI.eq_of_le (m := m.conjCocharacter g⁻¹) (by
    rwa [m.parabolicDefiningHopfIdeal_conjCocharacter, ← conjugate_le_iff_le_conjugate_inv])
  rw [← h, m.parabolicDefiningHopfIdeal_conjCocharacter, conjugate_conjugate_inv]

end IsMinimalDynamicParabolic

/-- Being a minimal dynamic parabolic subgroup is invariant under conjugation by a rational point.
-/
@[simp]
theorem isMinimalDynamicParabolic_conjugate_iff {I : HopfIdeal R H} (g : WithConv (H →ₐ[R] R)) :
    IsMinimalDynamicParabolic (I.conjugate g) ↔ IsMinimalDynamicParabolic I :=
  ⟨fun hI ↦ by simpa using hI.conjugate g⁻¹, fun hI ↦ hI.conjugate g⟩

/-- **Every dynamic parabolic subgroup contains a minimal one**, for an affine group with noetherian
coordinate ring, for instance a group of finite type over a field. -/
theorem exists_isMinimalDynamicParabolic_ge [IsNoetherianRing H]
    (l : H →ₐc[R] LaurentPolynomial R) :
    ∃ m : H →ₐc[R] LaurentPolynomial R,
      parabolicDefiningHopfIdeal l ≤ parabolicDefiningHopfIdeal m ∧
      IsMinimalDynamicParabolic (parabolicDefiningHopfIdeal m) := by
  obtain ⟨_, hl, ⟨⟨m, rfl⟩, hm⟩⟩ := exists_maximal_ge_of_wellFoundedGT
    (· ∈ Set.range (parabolicDefiningHopfIdeal (R := R) (H := H))) _ ⟨l, rfl⟩
  exact ⟨m, hl, ⟨m, rfl⟩, hm⟩

end Ring

/-! ### Cocharacters through a split torus -/

section SmoothConnected

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)]

/-- `IsMinimalDynamicParabolic.pairing_ne_zero` for a split torus with a basis of characters. -/
private theorem IsMinimalDynamicParabolic.pairing_ne_zero_of_basis {σ : Type u}
    {π : H →ₐc[k] MonoidAlgebra k (Multiplicative (σ →₀ ℤ))}
    {ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ}
    (h : IsMinimalDynamicParabolic (parabolicDefiningHopfIdeal (π.cocharacter ψ)))
    {χ : Multiplicative (σ →₀ ℤ)} (hχ : χ ∈ Derivation.nontrivialAdjointWeights π) :
    DiagonalizableGroup.pairing χ ψ ≠ 0 := by
  intro hχψ
  obtain ⟨ρ, hρ⟩ := π.exists_forall_nontrivialAdjointWeights_pairing_ne_zero
  -- For large `N` the parabolic subgroup of `N ψ + ρ'` is contained in that of `ψ`, so they are
  -- equal.
  have key (ρ' : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) :
      0 ≤ DiagonalizableGroup.pairing χ ρ' := by
    obtain ⟨N, hN⟩ := ((Derivation.finite_nontrivialAdjointWeights π).image
      fun χ ↦ |DiagonalizableGroup.pairing χ ρ'|).bddAbove
    have hpair (χ) : DiagonalizableGroup.pairing χ (ψ ^ (N + 1) * ρ') =
        (N + 1) * DiagonalizableGroup.pairing χ ψ + DiagonalizableGroup.pairing χ ρ' := by
      rw [DiagonalizableGroup.pairing_mul_right, DiagonalizableGroup.pairing_zpow_right]
    have hle : parabolicDefiningHopfIdeal (π.cocharacter ψ) ≤
        parabolicDefiningHopfIdeal (π.cocharacter (ψ ^ (N + 1) * ρ')) := by
      refine (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff (H := .of k H) π _ _).mpr
        fun χ' hχ' h0 ↦ ?_
      have hb := abs_le.mp (hN ⟨χ', hχ', rfl⟩)
      rw [hpair] at h0
      by_contra! hneg
      nlinarith [abs_nonneg (DiagonalizableGroup.pairing χ' ρ')]
    have h0 := (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff (H := .of k H) π ψ _).mp
      (h.eq_of_le hle).le χ hχ hχψ.ge
    rwa [hpair, hχψ, mul_zero, zero_add] at h0
  have h₁ := key ρ⁻¹
  rw [DiagonalizableGroup.pairing_inv_right] at h₁
  exact hρ χ hχ (le_antisymm (by linarith) (key ρ))

/-- **A cocharacter of a split torus with minimal dynamic parabolic subgroup is regular**: let `π`
present a homomorphism from a diagonalizable group `D(X)` with torsion-free character group to a
smooth connected affine group over a field. If `P(ψ)` is minimal for a cocharacter `ψ` of `D(X)`,
then `⟨χ, ψ⟩ ≠ 0` for every nontrivial adjoint weight `χ`. -/
theorem IsMinimalDynamicParabolic.pairing_ne_zero {X : Type*} [CommGroup X] [IsMulTorsionFree X]
    {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ}
    (h : IsMinimalDynamicParabolic (parabolicDefiningHopfIdeal (π.cocharacter ψ)))
    {χ : X} (hχ : χ ∈ Derivation.nontrivialAdjointWeights π) :
    DiagonalizableGroup.pairing χ ψ ≠ 0 := by
  -- Factor `π` through a split torus with a basis of characters.
  obtain ⟨n, π', -, q, -, rfl⟩ :=
    exists_isMaximalSplitTorus_mapDomainBialgHom_comp_eq (H := .of k H) π
  rw [Derivation.mem_nontrivialAdjointWeights,
    Derivation.adjointWeightSpace_mapDomainBialgHom_comp] at hχ
  obtain ⟨χ', rfl, hχ'⟩ : ∃ χ', q χ' = χ ∧ Derivation.adjointWeightSpace π' χ' ≠ ⊥ := by
    by_contra! h0
    exact hχ.2 (iSup₂_eq_bot.mpr h0)
  have hψ := BialgHom.cocharacter_comp_of_comp_eq _ (BialgHom.comp_id _) ψ (f := q) (π' := π')
  rw [BialgHom.comp_id] at hψ
  rw [hψ] at h
  have h' := h.pairing_ne_zero_of_basis (χ := χ')
    (Derivation.mem_nontrivialAdjointWeights.mpr ⟨fun h1 ↦ hχ.1 (by rw [h1, map_one]), hχ'⟩)
  rwa [DiagonalizableGroup.pairing_def, MonoidHom.comp_apply,
    ← DiagonalizableGroup.pairing_def] at h'

/-- **The Levi subgroup of a minimal dynamic parabolic subgroup is the centralizer of every split
torus that contains its cocharacter**: if `P(ψ)` is minimal for a cocharacter `ψ` of a split torus
`S`, then `Z(ψ) = Z_G(S)`. -/
theorem IsMinimalDynamicParabolic.leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal
    {X : Type u} [CommGroup X] [IsMulTorsionFree X] {π : H →ₐc[k] MonoidAlgebra k X}
    {ψ : X →* Multiplicative ℤ}
    (h : IsMinimalDynamicParabolic (parabolicDefiningHopfIdeal (π.cocharacter ψ))) :
    leviDefiningHopfIdeal (π.cocharacter ψ) = π.centralizerHopfIdeal :=
  BialgHom.leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal fun _ hχ ↦ h.pairing_ne_zero hχ

/-- **The centralizer of a maximal split torus is anisotropic modulo its center.** Let `S` be a
maximal split torus of a smooth connected affine group over a field, and let `ψ` be a regular
cocharacter of `S`, so that `Z(ψ) = Z_G(S)`. Then every cocharacter of `Z(ψ)` is central in `Z(ψ)`.
-/
theorem IsMaximalSplitTorus.isAnisotropicModCenter_levi {X : Type u} [CommGroup X]
    {π : H →ₐc[k] MonoidAlgebra k X} {hπ : Function.Surjective π}
    (hS : IsMaximalSplitTorus k (.of k H) (kerOfSurjective π hπ)) {ψ : X →* Multiplicative ℤ}
    (hψ : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ ≠ 0) :
    (BialgHom.id k
      (H ⧸ (leviDefiningHopfIdeal (π.cocharacter ψ)).toIdeal)).IsAnisotropicModCenter := by
  rw [BialgHom.isAnisotropicModCenter_id_quotient_iff]
  intro m hm
  -- A cocharacter of `Z_G(S)` commutes with `S`, so it is a cocharacter of `S`.
  obtain ⟨q, hq⟩ := hS.exists_mapDomainBialgHom_comp_eq (H := .of k H)
    (f := (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp m) (by
      rw [← BialgHom.leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal hψ]
      intro x hx
      have := BialgHom.mem_ker_toAlgHom_toRingHom.mp (hm hx)
      simp [RingHom.mem_ker, this])
  rw [← BialgHom.cocharacter_eq_iff.mpr hq,
    BialgHom.leviDefiningHopfIdeal_cocharacter_le_iff]
  exact fun χ hχ h ↦ absurd h (hψ χ hχ)

/-- **The Levi subgroup of a minimal dynamic parabolic subgroup is anisotropic modulo its center**,
for a smooth connected affine group over a field. -/
theorem IsMinimalDynamicParabolic.isAnisotropicModCenter_levi {l : H →ₐc[k] LaurentPolynomial k}
    (h : IsMinimalDynamicParabolic (parabolicDefiningHopfIdeal l)) :
    (BialgHom.id k (H ⧸ (leviDefiningHopfIdeal l).toIdeal)).IsAnisotropicModCenter := by
  obtain ⟨n, π, hπ, ψ, hS, rfl⟩ :=
    exists_isMaximalSplitTorus_cocharacter_eq (H := .of k H) l
  exact hS.isAnisotropicModCenter_levi fun _ hχ ↦ h.pairing_ne_zero hχ

/-- **A minimal dynamic parabolic subgroup comes from a maximal split torus.** Let `P` be a minimal
dynamic parabolic subgroup of a smooth connected affine group over a field. Then there are a maximal
split torus `S`, presented by `π`, and a cocharacter `ψ` of `S`, regular for the adjoint weights,
with `P = P(ψ)`. The Levi subgroup `Z(ψ)` of `P` is the centralizer of `S`. -/
theorem IsMinimalDynamicParabolic.exists_isMaximalSplitTorus_parabolic_eq {I : HopfIdeal k H}
    (hI : IsMinimalDynamicParabolic I) :
    ∃ (n : ℕ) (π : H →ₐc[k] MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)))
      (hπ : Function.Surjective π)
      (ψ : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative ℤ),
      IsMaximalSplitTorus k (.of k H) (kerOfSurjective π hπ) ∧
        parabolicDefiningHopfIdeal (π.cocharacter ψ) = I ∧
        leviDefiningHopfIdeal (π.cocharacter ψ) = π.centralizerHopfIdeal ∧
        ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ ≠ 0 := by
  obtain ⟨l, rfl⟩ := hI.exists_eq
  obtain ⟨n, π, hπ, ψ, hS, rfl⟩ :=
    exists_isMaximalSplitTorus_cocharacter_eq (H := .of k H) l
  exact ⟨n, π, hπ, ψ, hS, rfl, hI.leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal,
    fun _ hχ ↦ hI.pairing_ne_zero hχ⟩

end SmoothConnected

/-! ### Reductive groups in characteristic zero -/

section Reductive

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- If the Levi subgroup of `P(l)` is anisotropic modulo its center, then `P(l)` is minimal. -/
private theorem isMinimalDynamicParabolic_of_isAnisotropicModCenter
    (hH : reductiveCommHopfAlgProperty k (.of k H)) {l : H →ₐc[k] LaurentPolynomial k}
    (hl : (BialgHom.id k (H ⧸ (leviDefiningHopfIdeal l).toIdeal)).IsAnisotropicModCenter) :
    IsMinimalDynamicParabolic (parabolicDefiningHopfIdeal l) := by
  rw [isMinimalDynamicParabolic_parabolicDefiningHopfIdeal_iff]
  intro m hm
  have : HasCentralRadical k (Derivation k H (Bialgebra.CounitAlgebra k H k)) :=
    hH.hasCentralRadical_lieAlgebra
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero k H
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  have hm' : (parabolicDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom :=
    (HopfIdeal.toIdeal_le_toIdeal.mpr hm).trans m.parabolicDefiningHopfIdeal_le_ker
  let t := (MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1
  -- The Lie algebra of `P(n)` is the layer `0` of the filtration by the eigenvalues of
  -- `ad (dn(1))`.
  have hlayer (n : H →ₐc[k] LaurentPolynomial k) :
      ((parabolicDefiningHopfIdeal n).lieSubalgebra (B := k)).toSubmodule =
        (LieFiltration.ofEigenspaceAd k (derivationComp (B := k) n t)).layer 0 := by
    rw [n.lieSubalgebra_parabolicDefiningHopfIdeal_eq_iSup_eigenspace,
      LieFiltration.ofEigenspaceAd_layer]
  refine eq_of_lieSubalgebra_eq_of_geometricallyConnected (K := _root_.CommHopfAlgCat.of k H)
    (m.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal)
    (l.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal) ?_
  rw [← LieSubalgebra.toSubmodule_inj, hlayer, hlayer]
  -- Compare `m` with its limit along `l`, a cocharacter of `Z(l)`, which is central there.
  refine LieFiltration.ofEigenspaceAd_layer_zero_eq_of_le
    (z := derivationComp (B := k) (l.limitBialgHom m hm') t) ?_ ?_ ?_ ?_
  · -- `ad (dm(1))` is diagonalizable with integer eigenvalues: its eigenspaces are the images of
    -- the weight spaces of `m`, which span.
    simp_rw [t, ← m.map_cotangentLinearEquiv_adjointWeightSpace_cocharacter, ← Submodule.map_iSup,
      m.adjointWeightSpace_eq_cocharacterWeightSpace, m.iSup_cocharacterWeightSpace_eq_top]
    exact Submodule.map_top _ |>.trans (LinearEquiv.range _)
  · rw [← hlayer, ← hlayer]
    exact lieSubalgebra_antitone (B := k) hm
  · have h := l.derivationComp_sub_derivationComp_limitBialgHom_mem m hm' t
    rw [← LieSubalgebra.mem_toSubmodule,
      l.lieSubalgebra_unipotentDefiningHopfIdeal_eq_iSup_eigenspace] at h
    simpa only [LieFiltration.ofEigenspaceAd_layer, Int.lt_iff_add_one_le, zero_add] using h
  · have h := lieSubalgebra_antitone (B := k)
      ((BialgHom.isAnisotropicModCenter_id_quotient_iff _).mp hl _
        (l.leviDefiningHopfIdeal_le_ker_limitBialgHom m hm'))
    rwa [← LieSubalgebra.toSubmodule_le_toSubmodule,
      BialgHom.lieSubalgebra_leviDefiningHopfIdeal_eq_eigenspace,
      BialgHom.lieSubalgebra_leviDefiningHopfIdeal_eq_eigenspace] at h

/-- **Minimality in terms of the Levi subgroup.** For a reductive group over a field of
characteristic zero, the dynamic parabolic subgroup `P(l)` is minimal exactly when its Levi subgroup
`Z(l)` is anisotropic modulo its center, that is, every cocharacter of `Z(l)` is central in `Z(l)`.
-/
theorem isMinimalDynamicParabolic_iff_isAnisotropicModCenter_levi
    (hH : reductiveCommHopfAlgProperty k (.of k H)) {l : H →ₐc[k] LaurentPolynomial k} :
    IsMinimalDynamicParabolic (parabolicDefiningHopfIdeal l) ↔
      (BialgHom.id k (H ⧸ (leviDefiningHopfIdeal l).toIdeal)).IsAnisotropicModCenter := by
  refine ⟨fun h ↦ ?_, isMinimalDynamicParabolic_of_isAnisotropicModCenter hH⟩
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero k H
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  exact h.isAnisotropicModCenter_levi

/-- **Minimality in terms of a maximal split torus.** Let `S` be a maximal split torus of a
reductive group over a field of characteristic zero, presented by `π`. For a cocharacter `ψ` of `S`,
the dynamic parabolic subgroup `P(ψ)` is minimal exactly when `ψ` is regular, that is, `⟨χ, ψ⟩ ≠ 0`
for every nontrivial weight `χ` of `S` on the Lie algebra. -/
theorem IsMaximalSplitTorus.isMinimalDynamicParabolic_cocharacter_iff
    (hH : reductiveCommHopfAlgProperty k (.of k H)) {X : Type u} [CommGroup X]
    {π : H →ₐc[k] MonoidAlgebra k X} {hπ : Function.Surjective π}
    (hS : IsMaximalSplitTorus k (.of k H) (kerOfSurjective π hπ)) {ψ : X →* Multiplicative ℤ} :
    IsMinimalDynamicParabolic (parabolicDefiningHopfIdeal (π.cocharacter ψ)) ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ ≠ 0 := by
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero k H
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  have := hS.isMulTorsionFree (H := .of k H)
  exact ⟨fun h _ hχ ↦ h.pairing_ne_zero hχ, fun h ↦
    isMinimalDynamicParabolic_of_isAnisotropicModCenter hH (hS.isAnisotropicModCenter_levi h)⟩

/-- **Every maximal split torus lies in a minimal dynamic parabolic subgroup**, for a reductive
group over a field of characteristic zero: a maximal split torus `S` has a cocharacter `ψ` such that
`P(ψ)` is minimal, with Levi subgroup the centralizer of `S`. -/
theorem IsMaximalSplitTorus.exists_isMinimalDynamicParabolic_cocharacter
    (hH : reductiveCommHopfAlgProperty k (.of k H)) {X : Type u} [CommGroup X]
    {π : H →ₐc[k] MonoidAlgebra k X} {hπ : Function.Surjective π}
    (hS : IsMaximalSplitTorus k (.of k H) (kerOfSurjective π hπ)) :
    ∃ ψ : X →* Multiplicative ℤ,
      IsMinimalDynamicParabolic (parabolicDefiningHopfIdeal (π.cocharacter ψ)) ∧
        leviDefiningHopfIdeal (π.cocharacter ψ) = π.centralizerHopfIdeal := by
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero k H
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  have := hS.isMulTorsionFree (H := .of k H)
  -- Choose a basis of the characters of `S`, that is, an isomorphism `u : ℤⁿ ≃ X`.
  obtain ⟨n, π', hπ', hker⟩ := (hS.splitTorus (H := .of k H)).exists_kerOfSurjective_eq
  obtain ⟨u, hu, -⟩ :=
    BialgHom.existsUnique_mulEquiv_mapDomainBialgHom_comp_eq_of_surjective π π' hπ hπ' fun a b ↦ by
      rw [← sub_eq_zero, ← map_sub, ← mem_kerOfSurjective π' hπ', hker, mem_kerOfSurjective,
        map_sub, sub_eq_zero]
  obtain ⟨ψ, hψ⟩ := π'.exists_forall_nontrivialAdjointWeights_pairing_ne_zero
  have h := ((hker ▸ hS).isMinimalDynamicParabolic_cocharacter_iff hH (hπ := hπ')).mpr hψ
  have hψu := BialgHom.cocharacter_comp_of_comp_eq π ((BialgHom.comp_id π).trans hu.symm)
    (ψ.comp u.symm.toMonoidHom)
  have huu : (ψ.comp u.symm.toMonoidHom).comp u.toMonoidHom = ψ := MonoidHom.ext fun x ↦ by simp
  rw [BialgHom.comp_id, huu] at hψu
  rw [← hψu] at h
  exact ⟨_, h, h.leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal⟩

end Reductive

end HopfIdeal

end TauCeti
