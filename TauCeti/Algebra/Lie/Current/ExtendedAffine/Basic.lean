/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Derivation
public import TauCeti.Algebra.Lie.Hom
public import TauCeti.Algebra.Lie.UniversalEnveloping.SemiDirect
import TauCeti.Algebra.Lie.SemiDirect.Line

/-!
# The extended affine algebra and its level enveloping algebras

Let `ĝ = L((t)) ⊕ R K` be the residue central extension of an invariant symmetric form `Φ` on a
Lie algebra `L` over a commutative ring `R`. The **extended affine algebra**
`ĝ' = ĝ ⋊ R d` adjoins the degree derivation `d = t d/dt`
(`TauCeti.CurrentAlgebra.vectorFieldExtensionDerivation` for `h = t`) to `ĝ`, as Mathlib's
semidirect sum (`TauCeti.CurrentAlgebra.extendedResidueExtension`). In it

`⁅d, x_n⁆ = n x_n` and `⁅d, K⁆ = 0`,

for the modes `x_n = tⁿ ⊗ x`, and `K` is still central.

For a scalar `a`, write `U = U(ĝ) / (ι K - a)` and `U' = U(ĝ') / (ι K - a)`. The derivation `d`
of `ĝ` lifts to the derivation `vectorFieldEnvelopingDerivation` of `U`, so by
`TauCeti.UniversalEnvelopingAlgebra.CentralQuotient.semiDirectSumOreEquiv` the algebra `U'` is the
differential operator ring `U[X; d]` (`TauCeti.CurrentAlgebra.extendedEnvelopingOreEquiv`). Hence:

* the algebra map `U → U'` induced by `ĝ → ĝ'` is injective, over every commutative ring and for
  every `a`, including `a = 0` (`TauCeti.CurrentAlgebra.toExtendedEnveloping_injective`);
* `U'` is a free left `U`-module on the powers `dⁿ`: the isomorphism carries the left monomial
  basis `x Xⁿ` of the Ore extension to `x dⁿ`
  (`TauCeti.CurrentAlgebra.extendedEnvelopingOreEquiv_symm_monomial`);
* inner derivation by `d` restricts on `U` to the lifted degree derivation, and on the current
  generators `[d, ι(x_n)] = n ι(x_n)`
  (`TauCeti.CurrentAlgebra.ι_degreeElement_mul_sub_mul_envelopingι_single_tmul`).

Since the level comparison `levelEnvelopingEquiv` between `U(ĝ_Ψ) / (ι K - 1)` and
`U(ĝ_Φ) / (ι K - k)` for `Ψ = k • Φ` commutes with the degree derivations, it extends to an algebra
isomorphism between the corresponding enveloping algebras of the extended affine algebras, fixing
`d` (`TauCeti.CurrentAlgebra.extendedLevelEnvelopingEquiv`). This holds for every `k`, including
`k = 0`; it is an isomorphism of algebras, not one induced by a Lie algebra isomorphism.

The forms use Mathlib's residue convention `Res(f dg) Φ(x, y)`; the affine convention with level
form `κ` is the case `Φ = -κ`.

## Main definitions

* `TauCeti.CurrentAlgebra.extendedResidueExtension`: the extended affine algebra `ĝ ⋊ R d`.
* `TauCeti.CurrentAlgebra.toExtendedResidueExtension` and
  `TauCeti.CurrentAlgebra.degreeElement`: the inclusion of `ĝ` and the adjoined element `d`.
* `TauCeti.CurrentAlgebra.extendedResidueExtensionProdEquiv`: the coordinates `(x, t) ↦ x + t d`.
* `TauCeti.CurrentAlgebra.extendedResidueExtensionAutHom`: the extension to `ĝ ⋊ R d` of an action
  on `ĝ` which preserves `t d/dt` up to the inner derivations of a cocycle with values in `ĝ`.
* `TauCeti.CurrentAlgebra.toExtendedEnveloping`: the algebra map `U → U'`.
* `TauCeti.CurrentAlgebra.constantCurrent`: the Lie algebra morphism `x ↦ x ⊗ 1` from `L` to `U'`,
  and `TauCeti.CurrentAlgebra.constantCurrentLieRingModule`, the `L`-module structure it gives to
  every `U'`-module.
* `TauCeti.CurrentAlgebra.extendedEnvelopingOreEquiv`: the isomorphism `U' ≃ U[X; d]`.
* `TauCeti.CurrentAlgebra.extendedLevelEnvelopingEquiv`: the level comparison for `U'`.

## References

* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Chapter 7, for the extended affine
  algebra obtained by adjoining the derivation `t d/dt` to the affine central extension.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open HahnSeries LieAlgebra LieAlgebra.SemiDirectSum TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement centralElement_mem_center envelopingι)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

-- The ring of scalars is the one-dimensional abelian Lie algebra spanned by `d`, and associative
-- algebras are Lie algebras under the commutator.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "C" => currentAlgebra R L

/-! ### The extended affine algebra -/

section Extension

variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "E" => ofTwoCocycle c
local notation "δ" => vectorFieldExtensionDerivation Φ hΦ hΦs (single 1 1)
local notation "ψ" => LieDerivation.lineHom (vectorFieldExtensionDerivation Φ hΦ hΦs (single 1 1))

/-- **The extended affine algebra** `ĝ ⋊ R d`: the residue central extension `ĝ = L((t)) ⊕ R K` of
`Φ` with the degree derivation `d = t d/dt` adjoined, so that `⁅d, x_n⁆ = n x_n` and
`⁅d, K⁆ = 0`. -/
def extendedResidueExtension : Type _ :=
  E ⋊⁅(vectorFieldExtensionDerivation Φ hΦ hΦs (single 1 1)).lineHom⁆ R

instance : LieRing (extendedResidueExtension Φ hΦ hΦs) :=
  inferInstanceAs (LieRing (E ⋊⁅ψ⁆ R))

instance : LieAlgebra R (extendedResidueExtension Φ hΦ hΦs) :=
  inferInstanceAs (LieAlgebra R (E ⋊⁅ψ⁆ R))

local notation "E'" => extendedResidueExtension Φ hΦ hΦs

/-- The inclusion of the residue central extension `ĝ` in the extended affine algebra. -/
def toExtendedResidueExtension : E →ₗ⁅R⁆ E' :=
  inl ψ

/-- The adjoined degree element `d` of the extended affine algebra. -/
def degreeElement : E' :=
  inr ψ (1 : R)

/-- The inclusion of `ĝ` in the extended affine algebra is injective. -/
theorem toExtendedResidueExtension_injective :
    Function.Injective (toExtendedResidueExtension Φ hΦ hΦs) :=
  inl_injective ψ

/-- Every element of the extended affine algebra is `x + t • d` for some `x ∈ ĝ` and `t ∈ R`. -/
theorem exists_eq_add_smul_degreeElement (y : E') :
    ∃ (x : E) (t : R), y = toExtendedResidueExtension Φ hΦ hΦs x + t • degreeElement Φ hΦ hΦs :=
  -- The decomposition `y = inl y.left + y.right • inr 1` of the underlying semidirect sum.
  have h (y : E ⋊⁅ψ⁆ R) : y = inl ψ y.left + y.right • inr ψ 1 := by ext <;> simp
  ⟨_, _, h y⟩

/-- **Linear coordinates on the extended affine algebra**: `(x, t) ↦ x + t d` identifies `ĝ × R`
with `ĝ' = ĝ ⋊ R d` as an `R`-module. -/
def extendedResidueExtensionProdEquiv : (E × R) ≃ₗ[R] E' :=
  (toProdl ψ).symm

@[simp]
theorem extendedResidueExtensionProdEquiv_apply (p : E × R) :
    extendedResidueExtensionProdEquiv Φ hΦ hΦs p =
      toExtendedResidueExtension Φ hΦ hΦs p.1 + p.2 • degreeElement Φ hΦ hΦs :=
  -- The decomposition `⟨x, t⟩ = inl x + t • inr 1` in the underlying semidirect sum.
  have h : (toProdl ψ).symm p = inl ψ p.1 + p.2 • inr ψ 1 := by ext <;> simp
  h

/-- The coordinates of an element `x` of `ĝ` are `(x, 0)`. -/
@[simp]
theorem extendedResidueExtensionProdEquiv_symm_toExtendedResidueExtension (x : E) :
    (extendedResidueExtensionProdEquiv Φ hΦ hΦs).symm (toExtendedResidueExtension Φ hΦ hΦs x) =
      (x, 0) := by
  simp [LinearEquiv.symm_apply_eq]

/-- The coordinates of the degree element are `(0, 1)`. -/
@[simp]
theorem extendedResidueExtensionProdEquiv_symm_degreeElement :
    (extendedResidueExtensionProdEquiv Φ hΦ hΦs).symm (degreeElement Φ hΦ hΦs) = (0, 1) := by
  simp [LinearEquiv.symm_apply_eq]

/-- **The degree element acts by the degree derivation**: `⁅d, x⁆ = t x'` for `x ∈ ĝ`. -/
theorem lie_degreeElement_toExtendedResidueExtension (x : E) :
    ⁅degreeElement Φ hΦ hΦs, toExtendedResidueExtension Φ hΦ hΦs x⁆ =
      toExtendedResidueExtension Φ hΦ hΦs (δ x) :=
  LieDerivation.lie_inr_lineHom_one_inl δ x

/-- **The bracket of the extended affine algebra in coordinates**:
`⁅x + s d, y + t d⁆ = ⁅x, y⁆ + s y' - t x'`, where `'` is the degree derivation of `ĝ`. -/
theorem lie_extendedResidueExtensionProdEquiv (p q : E × R) :
    ⁅extendedResidueExtensionProdEquiv Φ hΦ hΦs p, extendedResidueExtensionProdEquiv Φ hΦ hΦs q⁆ =
      extendedResidueExtensionProdEquiv Φ hΦ hΦs (⁅p.1, q.1⁆ + p.2 • δ q.1 - q.2 • δ p.1, 0) := by
  have h : ⁅toExtendedResidueExtension Φ hΦ hΦs p.1, degreeElement Φ hΦ hΦs⁆ =
      -toExtendedResidueExtension Φ hΦ hΦs (δ p.1) := by
    rw [← lie_skew, lie_degreeElement_toExtendedResidueExtension]
  simp only [extendedResidueExtensionProdEquiv_apply, lie_add, add_lie, lie_smul, smul_lie,
    lie_self, lie_degreeElement_toExtendedResidueExtension, h, map_sub, map_add, map_smul,
    LieHom.map_lie, zero_smul]
  module

/-- **The degree element on modes**: `⁅d, x_n⁆ = n x_n` for `x_n = r tⁿ ⊗ x`. -/
theorem lie_degreeElement_toExtendedResidueExtension_ofProd_single_tmul (n : ℤ) (r : R) (x : L) :
    ⁅degreeElement Φ hΦ hΦs, toExtendedResidueExtension Φ hΦ hΦs (ofProd c (single n r ⊗ₜ x, 0))⁆ =
      n • toExtendedResidueExtension Φ hΦ hΦs (ofProd c (single n r ⊗ₜ x, 0)) := by
  have h : ofProd c (n • (single n r ⊗ₜ x), 0) = n • ofProd c (single n r ⊗ₜ x, 0) := by
    simpa [coe_ofProdLinearEquiv] using map_zsmul (ofProdLinearEquiv c) n (single n r ⊗ₜ x, 0)
  rw [lie_degreeElement_toExtendedResidueExtension, vectorFieldExtensionDerivation_ofProd,
    vectorFieldDerivation_single_one_single_tmul, h, map_zsmul]

/-- **The degree element commutes with `K`.** -/
@[simp]
theorem lie_degreeElement_centralElement :
    ⁅degreeElement Φ hΦ hΦs,
      toExtendedResidueExtension Φ hΦ hΦs (centralElement c)⁆ = 0 := by
  rw [lie_degreeElement_toExtendedResidueExtension, vectorFieldExtensionDerivation_centralElement,
    map_zero]

/-- **`K` is central in the extended affine algebra.** -/
theorem toExtendedResidueExtension_centralElement_mem_center :
    toExtendedResidueExtension Φ hΦ hΦs (centralElement c) ∈ center R E' := by
  refine (LieModule.mem_maxTrivSubmodule R E' E' _).2 fun y ↦ ?_
  obtain ⟨x, t, rfl⟩ := exists_eq_add_smul_degreeElement Φ hΦ hΦs y
  rw [add_lie, smul_lie, lie_degreeElement_centralElement, smul_zero, add_zero, ← LieHom.map_lie,
    (LieModule.mem_maxTrivSubmodule R E E _).1 (centralElement_mem_center c) x, map_zero]

/-- **Extending an action to the degree element.** Let a group or a monoid act on `ĝ` by
automorphisms `φ g` with `φ g (t x') = t (φ g x)' + ⁅w g, φ g x⁆`, for elements with
`w (g h) = w g + φ g (w h)`. Then `g · (x + s d) = φ g x + s (w g + d)` is an action on the extended
affine algebra. -/
def extendedResidueExtensionAutHom {Γ : Type*} [Monoid Γ] (φ : Γ →* (E ≃ₗ⁅R⁆ E)) (w : Γ → E)
    (hw : ∀ g h, w (g * h) = w g + φ g (w h)) (h : ∀ g x, φ g (δ x) = δ (φ g x) + ⁅w g, φ g x⁆) :
    Γ →* (E' ≃ₗ⁅R⁆ E') :=
  LieDerivation.lineAutHom δ φ w hw h

variable {Φ hΦ hΦs} in
/-- The extended action restricts to the given action on `ĝ`. -/
@[simp]
theorem extendedResidueExtensionAutHom_toExtendedResidueExtension {Γ : Type*} [Monoid Γ]
    {φ : Γ →* (E ≃ₗ⁅R⁆ E)} {w : Γ → E} (hw : ∀ g h, w (g * h) = w g + φ g (w h))
    (h : ∀ g x, φ g (δ x) = δ (φ g x) + ⁅w g, φ g x⁆) (g : Γ) (x : E) :
    extendedResidueExtensionAutHom Φ hΦ hΦs φ w hw h g (toExtendedResidueExtension Φ hΦ hΦs x) =
      toExtendedResidueExtension Φ hΦ hΦs (φ g x) :=
  -- The same equation in the underlying semidirect sum.
  have key : LieDerivation.lineAutHom δ φ w hw h g (inl ψ x) = inl ψ (φ g x) := by ext <;> simp
  key

variable {Φ hΦ hΦs} in
/-- The extended action moves the degree element by `g · d = w g + d`. -/
@[simp]
theorem extendedResidueExtensionAutHom_degreeElement {Γ : Type*} [Monoid Γ]
    {φ : Γ →* (E ≃ₗ⁅R⁆ E)} {w : Γ → E} (hw : ∀ g h, w (g * h) = w g + φ g (w h))
    (h : ∀ g x, φ g (δ x) = δ (φ g x) + ⁅w g, φ g x⁆) (g : Γ) :
    extendedResidueExtensionAutHom Φ hΦ hΦs φ w hw h g (degreeElement Φ hΦ hΦs) =
      toExtendedResidueExtension Φ hΦ hΦs (w g) + degreeElement Φ hΦ hΦs :=
  -- The same equation in the underlying semidirect sum.
  have key : LieDerivation.lineAutHom δ φ w hw h g (inr ψ 1) = inl ψ (w g) + inr ψ 1 := by
    ext <;> simp
  key

end Extension

/-! ### Its level enveloping algebras -/

section Enveloping

variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "UK" => CentralQuotient R (centralElement c) a
local notation "UK'" =>
  CentralQuotient R (toExtendedResidueExtension Φ hΦ hΦs (centralElement c)) a
local notation "dU" => vectorFieldEnvelopingDerivation Φ hΦ hΦs a (single 1 1)

/-- The algebra map `U(ĝ) / (ι K - a) → U(ĝ') / (ι K - a)` induced by the inclusion of `ĝ` in the
extended affine algebra `ĝ'`. -/
def toExtendedEnveloping : UK →ₐ[R] UK' :=
  CentralQuotient.map (toExtendedResidueExtension Φ hΦ hΦs) rfl

/-- The map `U → U'` is the inclusion of `ĝ` on generators. -/
@[simp]
theorem toExtendedEnveloping_ι (x : ofTwoCocycle c) :
    toExtendedEnveloping Φ hΦ hΦs a (CentralQuotient.ι (centralElement c) a x) =
      CentralQuotient.ι _ a (toExtendedResidueExtension Φ hΦ hΦs x) :=
  CentralQuotient.map_ι _ _ x

/-- **The level enveloping algebra of the extended affine algebra is a differential operator
ring.** `U(ĝ') / (ι K - a)` is the Ore extension of `U(ĝ) / (ι K - a)` by the lifted degree
derivation `t d/dt`, with `d` corresponding to the variable `X`. -/
def extendedEnvelopingOreEquiv :
    UK' ≃ₐ[R] OreExtension (AlgHom.id R UK) (derivationLieAlgebra.toSigmaDerivation dU) :=
  CentralQuotient.semiDirectSumOreEquiv (vectorFieldEnvelopingDerivation_ι Φ hΦ hΦs a (single 1 1))

/-- The isomorphism `U' ≃ U[X; d]` sends the image of `x ∈ U` to the constant `C x`. -/
@[simp]
theorem extendedEnvelopingOreEquiv_toExtendedEnveloping (x : UK) :
    extendedEnvelopingOreEquiv Φ hΦ hΦs a (toExtendedEnveloping Φ hΦ hΦs a x) = OreExtension.C x :=
  CentralQuotient.semiDirectSumOreEquiv_map_inl _ x

/-- The isomorphism `U' ≃ U[X; d]` sends `d` to the variable `X`. -/
@[simp]
theorem extendedEnvelopingOreEquiv_ι_degreeElement :
    extendedEnvelopingOreEquiv Φ hΦ hΦs a (CentralQuotient.ι _ a (degreeElement Φ hΦ hΦs)) =
      OreExtension.X :=
  CentralQuotient.semiDirectSumOreEquiv_ι_inr_one _

/-- **`U'` is free over `U` on the powers of `d`**: the inverse isomorphism sends the monomial
`x Xⁿ` to `x dⁿ`. -/
@[simp]
theorem extendedEnvelopingOreEquiv_symm_monomial (n : ℕ) (x : UK) :
    (extendedEnvelopingOreEquiv Φ hΦ hΦs a).symm (OreExtension.monomial n x) =
      toExtendedEnveloping Φ hΦ hΦs a x *
        CentralQuotient.ι _ a (degreeElement Φ hΦ hΦs) ^ n :=
  CentralQuotient.semiDirectSumOreEquiv_symm_monomial _ n x

/-- **`U(ĝ) / (ι K - a)` embeds in `U(ĝ') / (ι K - a)`**, over every commutative ring and for every
central value `a`, including `a = 0`. -/
theorem toExtendedEnveloping_injective : Function.Injective (toExtendedEnveloping Φ hΦ hΦs a) :=
  CentralQuotient.map_inl_injective (vectorFieldEnvelopingDerivation_ι Φ hΦ hΦs a (single 1 1))

/-- **Inner derivation by `d` restricts to the degree derivation**: in `U'`,
`d x - x d` is the image of `t x'` for every `x ∈ U`. -/
theorem ι_degreeElement_mul_sub_mul (x : UK) :
    CentralQuotient.ι _ a (degreeElement Φ hΦ hΦs) * toExtendedEnveloping Φ hΦ hΦs a x -
        toExtendedEnveloping Φ hΦ hΦs a x * CentralQuotient.ι _ a (degreeElement Φ hΦ hΦs) =
      toExtendedEnveloping Φ hΦ hΦs a ((dU : Module.End R UK) x) := by
  rw [sub_eq_iff_eq_add']
  exact CentralQuotient.ι_inr_mul_map_inl
    (vectorFieldEnvelopingDerivation_ι Φ hΦ hΦs a (single 1 1)) x

/-- **The degree element on the mode generators**: `[d, ι(x_n)] = n ι(x_n)` in `U'`. -/
theorem ι_degreeElement_mul_sub_mul_envelopingι_single_tmul (n : ℤ) (r : R) (x : L) :
    CentralQuotient.ι _ a (degreeElement Φ hΦ hΦs) *
          toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a (single n r ⊗ₜ x)) -
        toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a (single n r ⊗ₜ x)) *
          CentralQuotient.ι _ a (degreeElement Φ hΦ hΦs) =
      n • toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a (single n r ⊗ₜ x)) := by
  rw [ι_degreeElement_mul_sub_mul,
    vectorFieldEnvelopingDerivation_single_one_envelopingι_single_tmul, map_zsmul]

variable {N : Type*} [AddCommGroup N]
  [Module (CentralQuotient R (toExtendedResidueExtension Φ hΦ hΦs
    (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs))) a) N]

/-- **The degree element on a mode applied to a vector**: `d x_m w = x_m d w + m x_m w` in every
`U'`-module, for `x_m = r t^m ⊗ x`. -/
theorem ι_degreeElement_smul_toExtendedEnveloping_envelopingι_single_smul (m : ℤ) (r : R) (x : L)
    (w : N) :
    (CentralQuotient.ι _ a (degreeElement Φ hΦ hΦs) : UK') •
        toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a (single m r ⊗ₜ x)) • w =
      toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a (single m r ⊗ₜ x)) •
          (CentralQuotient.ι _ a (degreeElement Φ hΦ hΦs) : UK') • w +
        m • toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a (single m r ⊗ₜ x)) • w := by
  have h := ι_degreeElement_mul_sub_mul_envelopingι_single_tmul Φ hΦ hΦs a m r x
  rw [sub_eq_iff_eq_add'] at h
  rw [smul_smul, h, add_smul, mul_smul, smul_assoc]

/-- **The commutator relation of two currents on a vector**:
`u u' w = u' u w + ⁅u, u'⁆ w + a Res(u du') w` in every `U'`-module. -/
theorem toExtendedEnveloping_envelopingι_smul_toExtendedEnveloping_envelopingι_smul (u u' : C)
    (w : N) :
    toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a u) •
        toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a u') • w =
      toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a u') •
          toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a u) • w +
        (toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a ⁅u, u'⁆) • w +
          algebraMap R UK' (a * residuePairing R L Φ u u') • w) := by
  have h := congrArg (toExtendedEnveloping Φ hΦ hΦs a)
    (envelopingι_mul_sub_mul_residuePairing Φ hΦ hΦs a u u')
  rw [map_sub, map_mul, map_mul, map_add, AlgHom.commutes, sub_eq_iff_eq_add'] at h
  rw [smul_smul, h, add_smul, add_smul, mul_smul]

/-! ### The constant currents -/

/-- **The constant currents**: the Lie algebra morphism `x ↦ x ⊗ 1` from `L` to `U'`, as the
residue cocycle vanishes on constant currents. -/
def constantCurrent : L →ₗ⁅R⁆ UK' where
  toLinearMap := (toExtendedEnveloping Φ hΦ hΦs a).toLinearMap ∘ₗ envelopingι c a ∘ₗ
    TensorProduct.mk R R⸨X⸩ L 1
  map_lie' {x y} := by
    have h := congrArg (toExtendedEnveloping Φ hΦ hΦs a)
      (envelopingι_mul_sub_mul_residuePairing Φ hΦ hΦs a (1 ⊗ₜ x) (1 ⊗ₜ y))
    have h0 : residuePairing R L Φ (1 ⊗ₜ x) (1 ⊗ₜ y) = 0 := by
      simp [residuePairing_tmul, ← single_zero_one]
    rw [h0, mul_zero, map_zero, add_zero, map_sub, map_mul, map_mul,
      LieAlgebra.ExtendScalars.bracket_tmul, one_mul] at h
    exact h.symm

@[simp]
theorem constantCurrent_apply (x : L) : constantCurrent Φ hΦ hΦs a x =
    toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a (1 ⊗ₜ x)) :=
  (rfl)

variable (N) [Module R N]
  [IsScalarTower R (CentralQuotient R (toExtendedResidueExtension Φ hΦ hΦs
    (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs))) a) N]

/-- The `L`-module structure of a `U'`-module `N` through the constant currents: `x ∈ L` acts as
`x ⊗ 1`. It is not an instance, since `N` may carry other `L`-module structures. -/
@[instance_reducible]
def constantCurrentLieRingModule : LieRingModule L N :=
  LieRingModule.compLieHom N ((AlgHom.toLieHom (Algebra.lsmul R R N)).comp
    (constantCurrent Φ hΦ hΦs a))

/-- For the `L`-module structure through the constant currents, `x ∈ L` acts as `x ⊗ 1`. -/
theorem constantCurrentLieRingModule_apply (x : L) (n : N) :
    letI := constantCurrentLieRingModule Φ hΦ hΦs a N
    ⁅x, n⁆ = toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a (1 ⊗ₜ x)) • n :=
  (rfl)

/-- The `L`-module structure of a `U'`-module through the constant currents is `R`-linear. -/
theorem constantCurrentLieModule :
    letI := constantCurrentLieRingModule Φ hΦ hΦs a N
    LieModule R L N :=
  LieModule.compLieHom N ((AlgHom.toLieHom (Algebra.lsmul R R N)).comp
    (constantCurrent Φ hΦ hΦs a))

end Enveloping

/-! ### The level comparison -/

section Level

variable {Φ Ψ : LinearMap.BilinForm R L} (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)
  (hΨ : Ψ.lieInvariant L) (hΨs : Ψ.IsSymm) {k : R}

local notation "cΦ" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "cΨ" => twoCocycleOfBilinear R L Ψ hΨ hΨs

/-- **The level comparison for the extended affine algebra.** If `Ψ = k • Φ`, the level comparison
`levelEnvelopingEquiv` extends, fixing `d`, to an algebra isomorphism from
`U(ĝ'_Ψ) / (ι K - 1)` to `U(ĝ'_Φ) / (ι K - k)`. This holds for every `k`, including `k = 0`. -/
def extendedLevelEnvelopingEquiv (h : Ψ = k • Φ) :
    CentralQuotient R (toExtendedResidueExtension Ψ hΨ hΨs (centralElement cΨ)) 1 ≃ₐ[R]
      CentralQuotient R (toExtendedResidueExtension Φ hΦ hΦs (centralElement cΦ)) k :=
  -- The level comparison commutes with the identity twists and with the degree derivations.
  have hσ (x : CentralQuotient R (centralElement cΨ) 1) :
      levelEnvelopingEquiv hΦ hΦs hΨ hΨs h (AlgHom.id R _ x) =
        AlgHom.id R _ (levelEnvelopingEquiv hΦ hΦs hΨ hΨs h x) := by
    rw [AlgHom.id_apply, AlgHom.id_apply]
  have hδ (x : CentralQuotient R (centralElement cΨ) 1) :
      levelEnvelopingEquiv hΦ hΦs hΨ hΨs h (derivationLieAlgebra.toSigmaDerivation
          (vectorFieldEnvelopingDerivation Ψ hΨ hΨs 1 (single 1 1)) x) =
        derivationLieAlgebra.toSigmaDerivation
          (vectorFieldEnvelopingDerivation Φ hΦ hΦs k (single 1 1))
          (levelEnvelopingEquiv hΦ hΦs hΨ hΨs h x) := by
    rw [derivationLieAlgebra.coe_toSigmaDerivation, derivationLieAlgebra.coe_toSigmaDerivation]
    exact levelEnvelopingEquiv_vectorFieldEnvelopingDerivation hΦ hΦs hΨ hΨs h _ x
  ((extendedEnvelopingOreEquiv Ψ hΨ hΨs 1).trans
    (OreExtension.mapAlgEquiv (levelEnvelopingEquiv hΦ hΦs hΨ hΨs h) hσ hδ)).trans
      (extendedEnvelopingOreEquiv Φ hΦ hΦs k).symm

/-- On the image of `U(ĝ_Ψ) / (ι K - 1)`, the extended level comparison is the level
comparison. -/
@[simp]
theorem extendedLevelEnvelopingEquiv_toExtendedEnveloping (h : Ψ = k • Φ)
    (x : CentralQuotient R (centralElement cΨ) 1) :
    extendedLevelEnvelopingEquiv hΦ hΦs hΨ hΨs h (toExtendedEnveloping Ψ hΨ hΨs 1 x) =
      toExtendedEnveloping Φ hΦ hΦs k (levelEnvelopingEquiv hΦ hΦs hΨ hΨs h x) := by
  rw [extendedLevelEnvelopingEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    extendedEnvelopingOreEquiv_toExtendedEnveloping, OreExtension.mapAlgEquiv_C,
    AlgEquiv.symm_apply_eq, extendedEnvelopingOreEquiv_toExtendedEnveloping]

/-- The extended level comparison fixes the degree element `d`. -/
@[simp]
theorem extendedLevelEnvelopingEquiv_ι_degreeElement (h : Ψ = k • Φ) :
    extendedLevelEnvelopingEquiv hΦ hΦs hΨ hΨs h
        (CentralQuotient.ι _ 1 (degreeElement Ψ hΨ hΨs)) =
      CentralQuotient.ι _ k (degreeElement Φ hΦ hΦs) := by
  rw [extendedLevelEnvelopingEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    extendedEnvelopingOreEquiv_ι_degreeElement, OreExtension.mapAlgEquiv_X, AlgEquiv.symm_apply_eq,
    extendedEnvelopingOreEquiv_ι_degreeElement]

/-- On the image of `U(ĝ_Φ) / (ι K - k)`, the inverse extended level comparison is the inverse
level comparison. -/
@[simp]
theorem extendedLevelEnvelopingEquiv_symm_toExtendedEnveloping (h : Ψ = k • Φ)
    (x : CentralQuotient R (centralElement cΦ) k) :
    (extendedLevelEnvelopingEquiv hΦ hΦs hΨ hΨs h).symm (toExtendedEnveloping Φ hΦ hΦs k x) =
      toExtendedEnveloping Ψ hΨ hΨs 1 ((levelEnvelopingEquiv hΦ hΦs hΨ hΨs h).symm x) := by
  rw [AlgEquiv.symm_apply_eq, extendedLevelEnvelopingEquiv_toExtendedEnveloping,
    AlgEquiv.apply_symm_apply]

/-- The inverse extended level comparison fixes the degree element `d`. -/
@[simp]
theorem extendedLevelEnvelopingEquiv_symm_ι_degreeElement (h : Ψ = k • Φ) :
    (extendedLevelEnvelopingEquiv hΦ hΦs hΨ hΨs h).symm
        (CentralQuotient.ι _ k (degreeElement Φ hΦ hΦs)) =
      CentralQuotient.ι _ 1 (degreeElement Ψ hΨ hΨs) := by
  rw [AlgEquiv.symm_apply_eq, extendedLevelEnvelopingEquiv_ι_degreeElement]

end Level

end TauCeti.CurrentAlgebra
