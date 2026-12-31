/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Symplectic.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction.ResidueAction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Reduction
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.RingTheory.Valuation.Dominates
import TauCeti.RingTheory.Valuation.InfiniteGalois

/-!
# Symplectic isomorphisms survive specialization

Let `A` be a valuation ring with fraction field `F` and `π : A → k` a surjective ring map to a
field. Let `W₁` and `W₂` be elliptic curves over `F` with equations over `A` whose images `C₁` and
`C₂` under `π` are again elliptic, and let `N` be a positive integer invertible in `k`. This file
shows that if there is a symplectic isomorphism `W₁[N] ≃ W₂[N]`, equivariant for `Gal(L/F)` with
`L` a separably closed normal extension of `F`, then there is one `C₁[N] ≃ C₂[N]`, equivariant for
`Gal(Ω/k)` with `Ω` a separably closed extension of `k`.

The torsion over `Ω` is the same as over an algebraic closure of `Ω`
(`WeierstrassCurve.SymplecticTorsionEquiv.nonempty_of_algHom`), so assume `Ω` algebraically closed.
Choose a valuation `v` of `L` over `A` and an embedding `ψ` of its residue field `κ` into `Ω` over
`k`. Reduction at `v` followed by `ψ` (`WeierstrassCurve.torsionSpecialization`) is an isomorphism
`s_W : W[N](L) ≃ C[N](Ω)` for each of the two curves `W`, with the following properties.

* It is equivariant along pairs `(g, σ)` in `Gal(L/F) × Gal(Ω/k)` that are compatible: `g`
  preserves the valuation ring of `v` and `ψ (res (g x)) = σ (ψ (res x))` there.
* `e_N(s_W P, s_W Q) = ψ (res (e_N(P, Q)))`, as the Weil pairing commutes with good reduction.

Every `σ` is compatible with some `g`, by the surjectivity of the decomposition group of `v` onto
the automorphisms of `κ` over `k` (`ValuationSubring.exists_algEquiv_residue_eq`). The element `g`
and the map `ψ ∘ res` on roots of unity do not depend on the curve, so
`s_{W₂} ∘ α ∘ s_{W₁}⁻¹` is a symplectic isomorphism when `α` is.

## Main results

* `WeierstrassCurve.SymplecticTorsionEquiv.nonempty_of_forall_exists_residue_eq`: a symplectic
  isomorphism specializes at a valuation `v` when every `σ` is compatible with some `g`.
* `WeierstrassCurve.SymplecticTorsionEquiv.nonempty_of_algHom`: a symplectic isomorphism over an
  extension of a separably closed field `Ω` to which the automorphisms of `Ω` extend gives one over
  `Ω`.
* `WeierstrassCurve.SymplecticTorsionEquiv.nonempty_of_map_integralModel_eq`: **symplectic
  isomorphisms survive specialization**.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8.1 and VII.3.1.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter II, §9, for the decomposition
  group of a valuation of an infinite Galois extension.
-/

public section

open IsLocalRing TauCeti TauCeti.Isogeny
open scoped WeierstrassCurve

namespace WeierstrassCurve

open WeierstrassCurve.Affine

section Valuation

/-! ### Specialization at a valuation -/

variable {F L Γ₀ : Type*} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation L Γ₀) [DecidableEq L] {k Ω : Type*} [Field k] [Field Ω]
  [Algebra k (ResidueField v.valuationSubring)] [Algebra k Ω] [DecidableEq Ω]

/-- **Specializing a symplectic isomorphism at a valuation.** Let `W₁` and `W₂` over `F` have good
reduction at a valuation `v` of a separably closed extension `L`, with reduced curves the base
changes of `C₁` and `C₂` over `k`, and let `ψ` be a `k`-embedding of the residue field of `v` into
a separably closed field `Ω` in which `N` is invertible. If every `σ ∈ Gal(Ω/k)` is compatible with
some `g ∈ Gal(L/F)` at `v`, then a symplectic isomorphism `W₁[N] ≃ W₂[N]` induces one
`C₁[N] ≃ C₂[N]`. -/
theorem SymplecticTorsionEquiv.nonempty_of_forall_exists_residue_eq [IsSepClosed L]
    [IsSepClosed Ω] {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    [IsIntegral v.valuationSubring (W₁⁄L)] [IsIntegral v.valuationSubring (W₂⁄L)]
    {C₁ C₂ : WeierstrassCurve k} [C₁.IsElliptic] [C₂.IsElliptic]
    (h₁ : (integralModel v.valuationSubring (W₁⁄L)).map (residue v.valuationSubring) =
      C₁.baseChange (ResidueField v.valuationSubring))
    (h₂ : (integralModel v.valuationSubring (W₂⁄L)).map (residue v.valuationSubring) =
      C₂.baseChange (ResidueField v.valuationSubring))
    (ψ : ResidueField v.valuationSubring →ₐ[k] Ω)
    (hlift : ∀ σ : Ω ≃ₐ[k] Ω, ∃ g : L ≃ₐ[F] L, ∀ x (hx : x ∈ v.valuationSubring),
      ∃ hgx : g x ∈ v.valuationSubring, ψ (residue v.valuationSubring ⟨g x, hgx⟩) =
        σ (ψ (residue v.valuationSubring ⟨x, hx⟩)))
    {N : ℕ} [NeZero N] {hL : (N : L) ≠ 0} (hΩ : (N : Ω) ≠ 0)
    (α : SymplecticTorsionEquiv W₁ W₂ N hL) : Nonempty (SymplecticTorsionEquiv C₁ C₂ N hΩ) := by
  classical
  have hN : ((N : ℤ) : ResidueField v.valuationSubring) ≠ 0 := by
    rwa [← map_natCast ψ, _root_.map_ne_zero, ← Int.cast_natCast] at hΩ
  have : (integralModel v.valuationSubring (W₁⁄L)).IsElliptic :=
    (isElliptic_map_iff (residue v.valuationSubring)).mp <| by rw [h₁]; infer_instance
  have : (integralModel v.valuationSubring (W₂⁄L)).IsElliptic :=
    (isElliptic_map_iff (residue v.valuationSubring)).mp <| by rw [h₂]; infer_instance
  -- the maps underlying `s₁` and `s₂` are by definition the specialization maps
  let s₁ := AddEquiv.ofBijective _ ((W₁⁄L).torsionSpecialization_bijective v h₁ ψ hN)
  let s₂ := AddEquiv.ofBijective _ ((W₂⁄L).torsionSpecialization_bijective v h₂ ψ hN)
  refine ⟨α.transport hΩ s₁ s₂ (fun σ ↦ (hlift σ).imp fun g hg ↦
    ⟨W₁.torsionSpecialization_torsionGaloisAction v h₁ ψ hg N,
      W₂.torsionSpecialization_torsionGaloisAction v h₂ ψ hg N⟩) fun P Q P' Q' h ↦ ?_⟩
  refine Additive.toMul.injective <| Subtype.val_injective <| Units.val_injective ?_
  refine ((W₂⁄L).coe_weilPairing_torsionSpecialization v h₂ ψ N hL hΩ P' Q').trans <|
    .trans ?_ ((W₁⁄L).coe_weilPairing_torsionSpecialization v h₁ ψ N hL hΩ P Q).symm
  exact congrArg (fun x ↦ ψ (residue _ x)) <| Subtype.ext <|
    congr(((Additive.toMul $h : rootsOfUnity N L) : Lˣ).val)

end Valuation

section SeparablyClosed

/-! ### Descent to a separably closed field -/

/-- **Symplectic isomorphisms descend to a separably closed field.** Let `φ : Ω → Ω'` be a
`k`-embedding of separably closed fields such that every `k`-automorphism of `Ω` extends to `Ω'`,
for instance an algebraic closure of `Ω`. A symplectic isomorphism `C₁[N] ≃ C₂[N]` over `Ω'` gives
one over `Ω`, since the `N`-torsion is the same over the two fields. -/
theorem SymplecticTorsionEquiv.nonempty_of_algHom {k Ω Ω' : Type*} [Field k] [Field Ω] [Field Ω']
    [Algebra k Ω] [Algebra k Ω'] [IsSepClosed Ω] [IsSepClosed Ω'] [DecidableEq Ω] [DecidableEq Ω']
    (φ : Ω →ₐ[k] Ω') (hφ : ∀ σ : Ω ≃ₐ[k] Ω, ∃ τ : Ω' ≃ₐ[k] Ω', ∀ x, τ (φ x) = φ (σ x))
    {C₁ C₂ : WeierstrassCurve k} [C₁.IsElliptic] [C₂.IsElliptic] {N : ℕ} [NeZero N]
    {hΩ' : (N : Ω') ≠ 0} (hΩ : (N : Ω) ≠ 0) (α : SymplecticTorsionEquiv C₁ C₂ N hΩ') :
    Nonempty (SymplecticTorsionEquiv C₁ C₂ N hΩ) := by
  have hN : ((N : ℤ) : Ω) ≠ 0 := by rwa [Int.cast_natCast]
  -- the map underlying `s C` is by definition `C.torsionBaseChange φ N`
  let s (C : WeierstrassCurve k) [C.IsElliptic] :=
    AddEquiv.ofBijective _ (C.torsionBaseChange_bijective φ hN)
  have hs (C : WeierstrassCurve k) [C.IsElliptic] {σ : Ω ≃ₐ[k] Ω} {τ : Ω' ≃ₐ[k] Ω'}
      (h : ∀ x, τ (φ x) = φ (σ x)) (P : AddSubgroup.torsionBy (C⁄Ω').toAffine.Point (N : ℤ)) :
      (s C).symm (Multiplicative.toAdd (C.torsionGaloisAction N τ) P) =
        Multiplicative.toAdd (C.torsionGaloisAction N σ) ((s C).symm P) := by
    obtain ⟨P, rfl⟩ := (s C).surjective P
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_eq, AddEquiv.ofBijective_apply,
      AddEquiv.ofBijective_apply, C.torsionBaseChange_torsionGaloisAction φ h]
  refine ⟨α.transport hΩ (s C₁).symm (s C₂).symm
    (fun σ ↦ (hφ σ).imp fun τ hτ ↦ ⟨hs C₁ hτ, hs C₂ hτ⟩) ?_⟩
  refine (s C₁).surjective.forall₂.mpr fun P Q ↦ (s C₂).surjective.forall₂.mpr fun P' Q' h ↦ ?_
  simp only [AddEquiv.symm_apply_apply]
  refine Additive.toMul.injective <| Subtype.val_injective <| Units.val_injective <| φ.injective ?_
  refine (C₂.coe_weilPairing_torsionBaseChange φ N hΩ hΩ' P' Q').symm.trans <|
    .trans ?_ (C₁.coe_weilPairing_torsionBaseChange φ N hΩ hΩ' P Q)
  exact congr(((Additive.toMul $h : rootsOfUnity N Ω') : Ω'ˣ).val)

end SeparablyClosed

section ValuationRing

/-! ### Specialization along a map from a valuation ring to a field -/

variable {A F L k Ω : Type*} [CommRing A] [IsDomain A] [ValuationRing A] [Field F] [Algebra A F]
  [IsFractionRing A F] [Field L] [Algebra F L] [Normal F L] [IsSepClosed L] [DecidableEq L]
  [Field k] [Field Ω] [Algebra k Ω] [IsSepClosed Ω] [DecidableEq Ω]
  {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] [IsIntegral A W₁] [IsIntegral A W₂]
  {C₁ C₂ : WeierstrassCurve k} [C₁.IsElliptic] [C₂.IsElliptic]

/-- **Symplectic isomorphisms survive specialization.** Let `π : A → k` be a surjective ring map
from a valuation ring with fraction field `F` to a field, and let `W₁` and `W₂` be elliptic curves
over `F` with equations over `A` whose images under `π` are elliptic curves `C₁` and `C₂` over `k`.
Let `L` be a separably closed normal extension of `F` and `Ω` a separably closed extension of `k`,
and let `N` be invertible in `Ω`. If there is an isomorphism `W₁[N](L) ≃ W₂[N](L)` commuting with
`Gal(L/F)` and preserving the Weil pairing, there is an isomorphism `C₁[N](Ω) ≃ C₂[N](Ω)` commuting
with `Gal(Ω/k)` and preserving the Weil pairing. -/
theorem SymplecticTorsionEquiv.nonempty_of_map_integralModel_eq {π : A →+* k}
    (hπ : Function.Surjective π) (hC₁ : (integralModel A W₁).map π = C₁)
    (hC₂ : (integralModel A W₂).map π = C₂) {N : ℕ} [NeZero N] {hL : (N : L) ≠ 0}
    (hΩ : (N : Ω) ≠ 0) (α : SymplecticTorsionEquiv W₁ W₂ N hL) :
    Nonempty (SymplecticTorsionEquiv C₁ C₂ N hΩ) := by
  subst hC₁ hC₂
  wlog _ : IsAlgClosed Ω generalizing Ω
  · -- the torsion over `Ω` is that over its algebraic closure, where automorphisms of `Ω` extend
    classical
    have hΩ' : (N : AlgebraicClosure Ω) ≠ 0 := by
      rwa [← map_natCast (algebraMap Ω _), _root_.map_ne_zero]
    obtain ⟨β⟩ := this hΩ' inferInstance
    exact β.nonempty_of_algHom (IsScalarTower.toAlgHom k Ω _)
      (fun σ ↦ by simpa using σ.exists_algEquiv_apply_algebraMap (Ω := AlgebraicClosure Ω)) hΩ
  let : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F L := .of_algebraMap_eq' rfl
  have : IsLocalHom π := .of_surjective _ hπ
  -- extend the geometric point `A → k → Ω` to a valuation `v` of `L`
  obtain ⟨V, ψ₀, hVF, hψ₀⟩ :=
    ValuationRing.exists_valuationSubring_residue_eq (K := F) (L := L) ((algebraMap k Ω).comp π)
  obtain ⟨Γ, _, v, rfl⟩ : ∃ (Γ : Type _) (_ : LinearOrderedCommGroupWithZero Γ)
      (v : Valuation L Γ), v.valuationSubring = V := ⟨_, _, _, V.valuationSubring_valuation⟩
  have hmem (a : A) : algebraMap A L a ∈ v.valuationSubring :=
    IsScalarTower.algebraMap_apply A F L a ▸ (hVF _).mpr ⟨a, rfl⟩
  let : Algebra A v.valuationSubring := ((algebraMap A L).codRestrict _ hmem).toAlgebra
  -- both sides are the map `A → L`, by the definition of the two algebra structures just given
  have hRS : (algebraMap v.valuationSubring L).comp (algebraMap A v.valuationSubring) =
      (algebraMap F L).comp (algebraMap A F) := RingHom.ext fun _ ↦ rfl
  -- its residue field is an extension of `k` through `π`, embedded in `Ω`
  obtain ⟨φ, hφ⟩ : ∃ φ : k →+* ResidueField v.valuationSubring,
      ∀ a, φ (π a) = residue v.valuationSubring (algebraMap A _ a) :=
    ⟨RingHom.liftOfSurjective π hπ
      ⟨(residue _).comp (algebraMap A v.valuationSubring), fun a ha ↦ ψ₀.injective <|
        (hψ₀ a (hmem a)).trans <| by
          rw [RingHom.comp_apply, RingHom.mem_ker.mp ha, map_zero, map_zero]⟩,
      RingHom.liftOfSurjective_comp_apply π hπ _⟩
  -- the algebra map of this structure is by definition `φ`, which is used in `hres` and `ψ`
  let : Algebra k (ResidueField v.valuationSubring) := φ.toAlgebra
  have hres (a : A) : residue v.valuationSubring (algebraMap A _ a) =
      algebraMap k (ResidueField v.valuationSubring) (π a) := (hφ a).symm
  let ψ : ResidueField v.valuationSubring →ₐ[k] Ω :=
    { ψ₀ with
      commutes' := hπ.forall.mpr fun a ↦ (congrArg ψ₀ (hφ a)).trans (hψ₀ a (hmem a)) }
  obtain ⟨_, -, h₁⟩ := exists_isElliptic_integralModel_baseChange_and_map_residue_eq hRS hres W₁
  obtain ⟨_, -, h₂⟩ := exists_isElliptic_integralModel_baseChange_and_map_residue_eq hRS hres W₂
  refine α.nonempty_of_forall_exists_residue_eq v h₁ h₂ ψ (fun σ ↦ ?_) hΩ
  -- an element of `F` in the valuation ring of `v` lies in `A`, so `σ` fixes the image of its
  -- residue in `Ω`, and `σ` lifts to the decomposition group of `v`; as a function `ψ` is by
  -- definition `ψ₀`
  exact v.valuationSubring.exists_algEquiv_residue_eq (K := F) ψ₀
    ((σ : Ω →+* Ω).comp ψ₀) fun x hx ↦ by
      obtain ⟨a, rfl⟩ := (hVF x).mp hx
      exact (hψ₀ a hx).trans <| .symm <| (congrArg σ (hψ₀ a hx)).trans (σ.commutes (π a))

end ValuationRing

end WeierstrassCurve
