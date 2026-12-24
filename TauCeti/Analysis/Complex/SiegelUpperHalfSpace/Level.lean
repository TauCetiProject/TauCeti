/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Snake
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Family
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Stabilizer
import TauCeti.Algebra.Module.Rat
import TauCeti.Algebra.Module.ZLattice.Family.Stabilizer
import TauCeti.LinearAlgebra.Matrix.QuotSMulTop

/-!
# Torsion of the fibres of the Siegel family and stabilizers

For `Ω` in the Siegel upper half space `H_g`, the fibre of the Siegel family over `Ω` is the
complex torus `X_Ω = ℂ^g/Λ_Ω` with period lattice `Λ_Ω = Π_Ω(ℤ^{2g})`, where
`Π_Ω(a, b) = Ω a + b` (`TauCeti.siegelPeriod`). This file identifies the `N`-torsion of the fibres
with the lattice `ℤ^{2g}` modulo `N`, compatibly with the action of `Sp_{2g}(ℤ)`, and reads off
which elements of `Sp_{2g}(ℤ)` preserve this identification.

*Torsion.* For `N ≠ 0`, the `N`-torsion points of `X_Ω` are the classes of `N⁻¹ Π_Ω(l)` for
`l ∈ ℤ^{2g}`, and `[N⁻¹ Π_Ω(l)] ↦ l mod N` is an isomorphism
`X_Ω[N] ≃ ℤ^{2g} ⧸ N ℤ^{2g}` (`TauCeti.SiegelFamily.torsionEquiv`). It is the connecting map of
the exact sequence `0 → ℤ^{2g} → ℂ^g → X_Ω → 0` given by `Π_Ω`, which is an isomorphism because
multiplication by `N` is bijective on `ℂ^g`. Through it, the canonical basis of
`(ℤ/N)^{2g}` gives a basis of `X_Ω[N]` (a trivialization of `X_Ω[N]` by the lattice modulo `N`,
not yet shown to be compatible with the Weil pairing), and these bases vary with `Ω` through the
fixed lattice `ℤ^{2g}`.

*Equivariance.* An element `M = [[A, B], [C, D]]` of `Sp_{2g}(ℤ)` maps the fibre over `Ω` to the
fibre over `M · Ω` by `[z] ↦ [(C Ω + D)⁻ᵀ z]` (`TauCeti.SiegelFamily.fiberMap`), which is how it
acts on the family (`TauCeti.SiegelFamily.smul_fiberHomeomorph`). On torsion, this fibre map is the
lattice action `ρ(M) = M⁻ᵀ` modulo `N`
(`TauCeti.SiegelFamily.torsionEquiv_torsionByMap_fiberMap`), because the periods are equivariant,
`Π_{M · Ω}(M⁻ᵀ v) = (C Ω + D)⁻ᵀ Π_Ω(v)` (`TauCeti.siegelPeriod_smul`).

*Torsion and stabilizers.* An element `M` fixing `Ω` is an automorphism of the polarized
torus `X_Ω`. It fixes every `N`-torsion point of `X_Ω` exactly when `M ≡ 1 mod N`
(`TauCeti.SiegelFamily.forall_smul_fiberHomeomorph_eq_iff`), that is, when it preserves the
basis of `X_Ω[N]` above. For `N ≥ 3` such an `M` is the identity
(`TauCeti.SiegelFamily.eq_one_of_smul_eq_self_of_forall_smul_fiberHomeomorph_eq`): an element of
`Sp_{2g}(ℤ)` fixing `Ω` and every `N`-torsion point of `X_Ω`, with `N ≥ 3`, is the identity, by
Minkowski's lemma (`TauCeti.SiegelUpperHalfSpace.eq_one_of_smul_eq_self_of_map_eq_one`). The
bound is sharp: for `g ≥ 1`, some element `M ≠ 1` (for instance `-1`) fixes every point of `H_g`
and every `2`-torsion point of every fibre
(`TauCeti.SiegelFamily.exists_ne_one_forall_smul_eq_self_and_two_torsion`).

## Main definitions

* `TauCeti.SiegelFamily.fiberMap`: the additive map `X_Ω → X_{M · Ω}`, `[z] ↦ [(C Ω + D)⁻ᵀ z]`.
* `TauCeti.SiegelFamily.torsionEquiv`: the isomorphism `X_Ω[N] ≃ ℤ^{2g} ⧸ N ℤ^{2g}`.

## Main results

* `TauCeti.SiegelFamily.smul_fiberHomeomorph`: the action of `Sp_{2g}(ℤ)` on the family restricts
  to the fibre maps.
* `TauCeti.SiegelFamily.torsionEquiv_eq` and `TauCeti.SiegelFamily.coe_torsionEquiv_symm_mk`: the
  identification sends `[β]` to `l mod N` when `N β = Π_Ω(l)`, and `l mod N` to `[N⁻¹ Π_Ω(l)]`.
* `TauCeti.SiegelFamily.torsionEquiv_torsionByMap_fiberMap`: on `N`-torsion, the fibre map of `M`
  is `M⁻ᵀ` modulo `N`.
* `TauCeti.SiegelFamily.forall_smul_fiberHomeomorph_eq_iff`: an element fixing `Ω` fixes the
  `N`-torsion of `X_Ω` pointwise exactly when it is congruent to `1` modulo `N`.
* `TauCeti.SiegelFamily.eq_one_of_smul_eq_self_of_forall_smul_fiberHomeomorph_eq`: for `N ≥ 3`, an
  element fixing `Ω` and the `N`-torsion of `X_Ω` is the identity.
* `TauCeti.SiegelFamily.exists_ne_one_forall_smul_eq_self_and_two_torsion`: at level two, some
  element `M ≠ 1` (for instance `-1`) fixes every point of `H_g` and the `2`-torsion of every
  fibre.

## References

* Christina Birkenhake and Herbert Lange, *Complex Abelian Varieties*, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 8 (the universal
  family of polarized abelian varieties with level structure and the action of the symplectic
  group).
* G. Faltings, C.-L. Chai, *Degeneration of abelian varieties* (1990), Chapter I, §6.
* H. Minkowski, *Zur Theorie der positiven quadratischen Formen*, J. Reine Angew. Math. 101 (1887),
  196–202.
-/

public section

noncomputable section

open Function Matrix Module Submodule

namespace TauCeti

namespace SiegelFamily

open SiegelUpperHalfSpace

variable {g : ℕ}

/-! ### The fibre maps -/

/-- The fibre map `R_M(Ω) = (C Ω + D)⁻ᵀ` carries the period lattice at `Ω` into the period lattice
at `M · Ω`. -/
theorem range_siegelPeriod_le_comap (M : symplecticGroup (Fin g) ℤ) (Ω : SiegelUpperHalfSpace g) :
    LinearMap.range (siegelPeriod Ω) ≤
      (LinearMap.range (siegelPeriod (M • Ω))).comap (siegelFiberCocycle M Ω).toIntLinearMap :=
  LinearMap.range_le_comap_range_of_comp_eq (LinearMap.ext fun l ↦ (siegelPeriod_smul M Ω l).symm)

/-- **The fibre map** of `M = [[A, B], [C, D]]` in `Sp_{2g}(ℤ)`: the additive map from the fibre
over `Ω` to the fibre over `M · Ω` induced by the complex linear map `z ↦ (C Ω + D)⁻ᵀ z`
(`TauCeti.siegelFiberCocycle`). It is the restriction of the action of `M` on the family
(`TauCeti.SiegelFamily.smul_fiberHomeomorph`). -/
def fiberMap (M : symplecticGroup (Fin g) ℤ) (Ω : SiegelUpperHalfSpace g) :
    fiber Ω →+ fiber (M • Ω) :=
  (LinearMap.range (siegelPeriod Ω)).orbitRelQuotientMap _ (siegelFiberCocycle M Ω).toIntLinearMap
    (range_siegelPeriod_le_comap M Ω)

/-- The fibre map sends the class of `z` to the class of `(C Ω + D)⁻ᵀ z`. -/
@[simp]
theorem fiberMap_mk (M : symplecticGroup (Fin g) ℤ) (Ω : SiegelUpperHalfSpace g) (z : Fin g → ℂ) :
    fiberMap M Ω (Quotient.mk _ z) = Quotient.mk _ (siegelFiberCocycle M Ω z) :=
  Submodule.orbitRelQuotientMap_mk _ _ _ _ z

/-- **The action of `Sp_{2g}(ℤ)` restricts to the fibre maps**: `M` sends the point `x` of the fibre
over `Ω` to the point `fiberMap M Ω x` of the fibre over `M · Ω`. -/
theorem smul_fiberHomeomorph (M : symplecticGroup (Fin g) ℤ) (Ω : SiegelUpperHalfSpace g)
    (x : fiber Ω) :
    M • (fiberHomeomorph Ω x : SiegelFamily g) = fiberHomeomorph (M • Ω) (fiberMap M Ω x) := by
  induction x using Quotient.inductionOn with
  | h z => rw [fiberHomeomorph_mk, fiberMap_mk, fiberHomeomorph_mk, smul_mk]

/-! ### Torsion of the fibres -/

variable (N : ℕ) [NeZero N]

/-- **The `N`-torsion of a fibre of the Siegel family is the lattice modulo `N`**: the
isomorphism `X_Ω[N] ≃ ℤ^{2g} ⧸ N ℤ^{2g}` sending the class of `β` with `N β = Π_Ω(l)` to the class
of `l` (`TauCeti.SiegelFamily.torsionEquiv_eq`). It is the connecting map of the exact sequence
`0 → ℤ^{2g} → ℂ^g → X_Ω → 0`, an isomorphism because multiplication by `N` is bijective on
`ℂ^g`; its inverse sends the class of `l` to the class of `N⁻¹ Π_Ω(l)`
(`TauCeti.SiegelFamily.coe_torsionEquiv_symm_mk`). -/
def torsionEquiv (Ω : SiegelUpperHalfSpace g) :
    torsionBy ℤ (fiber Ω) (N : ℤ) ≃ₗ[ℤ] QuotSMulTop (N : ℤ) (Fin g ⊕ Fin g → ℤ) :=
  (siegelPeriod Ω).orbitRelQuotientTorsionByδEquiv (injective_siegelPeriod Ω) N
    (bijective_zsmul_of_ne_zero ℂ (Int.natCast_ne_zero.2 (NeZero.ne N)))

variable {N} in
/-- The identification of the `N`-torsion of `X_Ω` with the lattice modulo `N` sends the class of
`β` with `N β = Π_Ω(l)` to the class of `l`. -/
theorem torsionEquiv_eq {Ω : SiegelUpperHalfSpace g} (x : torsionBy ℤ (fiber Ω) (N : ℤ))
    {β : Fin g → ℂ} (hx : (x : fiber Ω) = Quotient.mk _ β) {l : Fin g ⊕ Fin g → ℤ}
    (hl : siegelPeriod Ω l = (N : ℤ) • β) :
    torsionEquiv N Ω x = Submodule.Quotient.mk l := by
  rw [torsionEquiv, LinearMap.orbitRelQuotientTorsionByδEquiv_apply]
  exact (siegelPeriod Ω).orbitRelQuotientTorsionByδ_eq (injective_siegelPeriod Ω) _ x hx hl

/-- The `N`-torsion point of `X_Ω` corresponding to the class of `l` modulo `N` is the class of
`N⁻¹ Π_Ω(l)`. -/
@[simp]
theorem coe_torsionEquiv_symm_mk (Ω : SiegelUpperHalfSpace g) (l : Fin g ⊕ Fin g → ℤ) :
    ((torsionEquiv N Ω).symm (Submodule.Quotient.mk l) : fiber Ω) =
      Quotient.mk _ ((N : ℂ)⁻¹ • siegelPeriod Ω l) :=
  (siegelPeriod Ω).orbitRelQuotientTorsionByδEquiv_symm_mk (injective_siegelPeriod Ω) _ _ <| by
    rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_natCast,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 (NeZero.ne N))]

/-- On `N`-torsion, any additive map `X_Ω → X_{Ω'}` induced by `z ↦ (C Ω + D)⁻ᵀ z`, where
`Ω' = M · Ω`, is the lattice action `ρ(M) = M⁻ᵀ` modulo `N`. This covers both the fibre map of `M`
and, over a fixed point of `M`, its automorphism of the fibre. -/
private theorem torsionEquiv_torsionByMap_of_mk {M : symplecticGroup (Fin g) ℤ}
    {Ω Ω' : SiegelUpperHalfSpace g} (h : M • Ω = Ω') (φ : fiber Ω →+ fiber Ω')
    (hφ : ∀ z, φ (Quotient.mk _ z) = Quotient.mk _ (siegelFiberCocycle M Ω z))
    (x : torsionBy ℤ (fiber Ω) (N : ℤ)) :
    torsionEquiv N Ω' (torsionByMap (N : ℤ) φ.toIntLinearMap x) =
      QuotSMulTop.map (N : ℤ) (siegelLatticeRepresentation M) (torsionEquiv N Ω x) := by
  subst h
  obtain rfl : φ = fiberMap M Ω :=
    AddMonoidHom.ext fun x ↦ Quotient.inductionOn x fun z ↦ (hφ z).trans (fiberMap_mk M Ω z).symm
  simp only [torsionEquiv, LinearMap.orbitRelQuotientTorsionByδEquiv_apply, fiberMap]
  exact (siegelPeriod Ω).orbitRelQuotientTorsionByδ_torsionByMap (injective_siegelPeriod Ω) _
    (injective_siegelPeriod (M • Ω)) (φ := (siegelFiberCocycle M Ω).toIntLinearMap)
    (ψ := siegelLatticeRepresentation M)
    (fun l ↦ by rw [AddMonoidHom.coe_toIntLinearMap]; exact (siegelPeriod_smul M Ω l).symm) x

/-- **Equivariance of the torsion identification**: on `N`-torsion, the fibre map of `M` from
`X_Ω` to `X_{M · Ω}` is the lattice action `ρ(M) = M⁻ᵀ` modulo `N`. -/
theorem torsionEquiv_torsionByMap_fiberMap (M : symplecticGroup (Fin g) ℤ)
    (Ω : SiegelUpperHalfSpace g) (x : torsionBy ℤ (fiber Ω) (N : ℤ)) :
    torsionEquiv N (M • Ω) (torsionByMap (N : ℤ) (fiberMap M Ω).toIntLinearMap x) =
      QuotSMulTop.map (N : ℤ) (siegelLatticeRepresentation M) (torsionEquiv N Ω x) :=
  torsionEquiv_torsionByMap_of_mk N rfl _ (fiberMap_mk M Ω) x

/-! ### Torsion and stabilizers -/

/-- Over a fixed point `Ω` of `M`, the point `x` of the fibre is fixed by `M` exactly when it is
fixed by the automorphism `[z] ↦ [(C Ω + D)⁻ᵀ z]` of `X_Ω`
(`TauCeti.torusFamilyFiberLinearPart`). -/
private theorem smul_fiberHomeomorph_eq_iff {M : symplecticGroup (Fin g) ℤ}
    {Ω : SiegelUpperHalfSpace g} (hM : M • Ω = Ω) (x : fiber Ω) :
    M • (fiberHomeomorph Ω x : SiegelFamily g) = fiberHomeomorph Ω x ↔
      torusFamilyFiberLinearPart siegelFiberCocycle siegelFiberCocycle_one siegelFiberCocycle_mul
        siegelPeriod siegelLatticeRepresentation siegelPeriod_smul hM x = x := by
  induction x using Quotient.inductionOn with
  | h z =>
    rw [torusFamilyFiberLinearPart_mk, ← (fiberHomeomorph Ω).injective.eq_iff, ← Subtype.coe_inj,
      fiberHomeomorph_mk, fiberHomeomorph_mk, smul_mk, hM]

/-- **An automorphism of a fibre fixes its `N`-torsion exactly when it is congruent to `1`
modulo `N`.** An element `M` of `Sp_{2g}(ℤ)` fixing `Ω` acts on the polarized torus `X_Ω`; it fixes
every `N`-torsion point of `X_Ω` if and only if `M ≡ 1 mod N`. -/
theorem forall_smul_fiberHomeomorph_eq_iff {M : symplecticGroup (Fin g) ℤ}
    {Ω : SiegelUpperHalfSpace g} (hM : M • Ω = Ω) :
    (∀ x ∈ torsionBy ℤ (fiber Ω) (N : ℤ),
        M • (fiberHomeomorph Ω x : SiegelFamily g) = fiberHomeomorph Ω x) ↔
      (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map (Int.castRingHom (ZMod N)) = 1 := by
  -- Through `torsionEquiv`, the condition is that `ρ(M) = M⁻ᵀ` is the identity modulo `N`.
  have hnat := torsionEquiv_torsionByMap_of_mk N hM
    (torusFamilyFiberLinearPart siegelFiberCocycle siegelFiberCocycle_one siegelFiberCocycle_mul
      siegelPeriod siegelLatticeRepresentation siegelPeriod_smul hM).toAddMonoidHom
    (torusFamilyFiberLinearPart_mk _ _ _ _ _ _ hM)
  have hρ : siegelLatticeRepresentation M = (siegelLatticeMap (M : Matrix _ _ ℤ)).mulVecLin :=
    LinearMap.ext fun v ↦ by simp
  have hdet : IsUnit (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).det := by
    simp [SymplecticGroup.det_eq_one M.property]
  rw [← map_siegelLatticeMap_eq_one_iff _ hdet,
    ← quotSMulTop_map_mulVecLin_eq_id_iff_map_eq_one, ← hρ]
  simp_rw [smul_fiberHomeomorph_eq_iff hM]
  refine ⟨fun h ↦ LinearMap.ext fun y ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := (torsionEquiv N Ω).surjective y
    rw [LinearMap.id_apply, ← hnat]
    exact congrArg _ (Subtype.ext ((coe_torsionByMap_apply _ _ _).trans (h x x.property)))
  · have h' := hnat ⟨x, hx⟩
    rw [h, LinearMap.id_apply, (torsionEquiv N Ω).injective.eq_iff] at h'
    exact (coe_torsionByMap_apply _ _ _).symm.trans (congrArg Subtype.val h')

omit [NeZero N] in
variable {N} in
/-- **Fixing the `N`-torsion with `N ≥ 3` leaves no nontrivial automorphisms**: an element of
`Sp_{2g}(ℤ)` that fixes `Ω` and every `N`-torsion point of the fibre `X_Ω`, for `N ≥ 3`, is the
identity. -/
theorem eq_one_of_smul_eq_self_of_forall_smul_fiberHomeomorph_eq (hN : 3 ≤ N)
    {M : symplecticGroup (Fin g) ℤ} {Ω : SiegelUpperHalfSpace g} (hM : M • Ω = Ω)
    (h : ∀ x ∈ torsionBy ℤ (fiber Ω) (N : ℤ),
      M • (fiberHomeomorph Ω x : SiegelFamily g) = fiberHomeomorph Ω x) :
    M = 1 :=
  have : NeZero N := ⟨by omega⟩
  eq_one_of_smul_eq_self_of_map_eq_one hN hM ((forall_smul_fiberHomeomorph_eq_iff N hM).1 h)

/-- **The level-two exception.** For `g ≥ 1`, some element `M ≠ 1` of `Sp_{2g}(ℤ)` fixes every
point of `H_g` and every `2`-torsion point of every fibre of the Siegel family; mathematically,
`-1` is such an element. So the bound `3 ≤ N` in
`TauCeti.SiegelFamily.eq_one_of_smul_eq_self_of_forall_smul_fiberHomeomorph_eq` is sharp. -/
theorem exists_ne_one_forall_smul_eq_self_and_two_torsion [NeZero g] :
    ∃ M : symplecticGroup (Fin g) ℤ, M ≠ 1 ∧ ∀ Ω : SiegelUpperHalfSpace g, M • Ω = Ω ∧
      ∀ x ∈ torsionBy ℤ (fiber Ω) 2,
        M • (fiberHomeomorph Ω x : SiegelFamily g) = fiberHomeomorph Ω x := by
  obtain ⟨M, hM1, hM2, hfix⟩ := exists_ne_one_map_two_eq_one_forall_smul_eq_self (g := g)
  exact ⟨M, hM1, fun Ω ↦ ⟨hfix Ω, (forall_smul_fiberHomeomorph_eq_iff 2 (hfix Ω)).2 hM2⟩⟩

end SiegelFamily

end TauCeti
