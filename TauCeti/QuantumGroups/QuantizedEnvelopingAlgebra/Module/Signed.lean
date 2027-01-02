/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.GradedAction
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.SignTwist
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Algebra.Ring.Int.Units.MonoidHom

/-!
# Signed modules over the quantized enveloping algebra

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q`, let `λ ∈ X` be a weight and let `σ`
be a character of the lattice `Y` with values in `{±1}`. The *signed weight space* `M_(λ,σ)`
consists of the vectors on which every `K_y` acts by `σ(y) q^⟨λ, y⟩`. A *signed module of sign `σ`*
is a module spanned by its signed weight spaces for `σ`; for the trivial character these are the
type-1 weight modules.

Pulling back along the sign twist `τ_σ` of `U` multiplies the signs of a module by `σ`. It is
therefore an equivalence from type-1 weight modules to signed modules of sign `σ`, and the pullback
of `M` is the tensor product `k_σ ⊗ M` with the one-dimensional module `k_σ` on which `U` acts
through the sign character of `σ`.

At a generic parameter in characteristic different from two, the pair `(λ, σ)` is determined by the
character `y ↦ σ(y) q^⟨λ, y⟩`, so the sum of the signed weight spaces over all pairs is direct.
In characteristic two all the signs act as `1`, and `σ` cannot be recovered.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.signedWeightSpace`: the signed weight space `M_(λ,σ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsSignedWeightModule`: signed modules of sign `σ`.
* `TauCeti.QuantizedEnvelopingAlgebra.SignModule`: the one-dimensional module `k_σ`.
* `TauCeti.QuantizedEnvelopingAlgebra.SignTwist`: the pullback of a module along `τ_σ`.
* `TauCeti.QuantizedEnvelopingAlgebra.toSignTwist`,
  `TauCeti.QuantizedEnvelopingAlgebra.ofSignTwist`: the identity maps between a module and its sign
  twist, the first one linear over `K` and the second one semilinear for `τ_σ`.
* `signTwistCongr`, `signTwistSignTwistEquiv`, `signTwistOneEquiv`, `signTwistEquivOfCastEq`, in the
  same namespace: the sign twist of an isomorphism, `k_σ ⊗ (k_σ ⊗ M) ≃ M`, `k_1 ⊗ M ≃ M`, and
  `k_σ ⊗ M ≃ k_τ ⊗ M` if `σ` and `τ` have the same values in the field.
* `TauCeti.QuantizedEnvelopingAlgebra.signTwistTensorEquiv`: the pullback of `M` along `τ_σ` is
  `k_σ ⊗ M`.
* `TauCeti.QuantizedEnvelopingAlgebra.typeOneEquivalenceSigned`: the pullback along `τ_σ` as an
  equivalence from type-1 weight modules to signed modules of sign `σ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.e_smul_mem_signedWeightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.f_smul_mem_signedWeightSpace`: `Eᵢ` and `Fᵢ` shift the weight
  by `±αᵢ` and preserve the sign.
* `TauCeti.QuantizedEnvelopingAlgebra.isSignedWeightModule_signTwist_iff`: the twist by `σ` has
  sign `τ` if and only if the module has sign `στ`.
* `TauCeti.QuantizedEnvelopingAlgebra.isSimpleModule_signTwist_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.isSemisimpleModule_signTwist_iff`: the sign twist preserves
  simple and semisimple modules.
* `TauCeti.QuantizedEnvelopingAlgebra.isPositiveLocallyFinite_signTwist_iff`: the sign twist
  preserves local finiteness of the positive half.
* `TauCeti.QuantizedEnvelopingAlgebra.zpow_pairing_eq_units_iff`: for generic `q`, if every
  `q^⟨μ, y⟩` is a sign, then `μ = 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.injective_sign_mul_zpow_pairing`: for generic `q` in
  characteristic different from two, the character `y ↦ σ(y) q^⟨λ, y⟩` determines `(σ, λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.not_injective_sign_mul_zpow_pairing`: in characteristic two
  it does not determine `σ`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_eq_sign_mul_zpow_pairing`: for generic `q`, every
  multiplicative function on `Y` with values in `±q^ℤ` has the form `y ↦ σ(y) q^⟨λ, y⟩`.
* `TauCeti.QuantizedEnvelopingAlgebra.iSupIndep_signedWeightSpace`: for generic `q` in
  characteristic different from two, the signed weight spaces of all signs and weights are
  independent.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197, Theorem 1.1, Remark 1.3 and
  Remark 2.2.
* J. C. Jantzen, *Lectures on Quantum Groups*, Chapter 5.
-/

public section

open Module CategoryTheory

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

/-! ### Signed weight spaces -/

section Defs

variable (M : Type*) [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- The **signed weight space** `M_(λ,σ)`: the vectors on which every `K_y` acts by
`σ(y) q^⟨λ, y⟩`. -/
noncomputable def signedWeightSpace (σ : Multiplicative Y →* ℤˣ) (lam : X) : Submodule K M :=
  ⨅ y, End.eigenspace (DistribSMul.toLinearMap K M (k D q y))
    (((σ (.ofAdd y) : ℤ) : K) * q ^ D.pairing lam y)

/-- A **signed module of sign `σ`**: the signed weight spaces for `σ` span `M`. At a generic
parameter their sum is direct (`IsSignedWeightModule.isInternal`). -/
def IsSignedWeightModule (σ : Multiplicative Y →* ℤˣ) : Prop :=
  ⨆ lam : X, signedWeightSpace D q M σ lam = ⊤

end Defs

section Basic

variable {D q} {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] {σ : Multiplicative Y →* ℤˣ} {lam : X}

/-- The signed weight space `M_(λ,σ)` is the joint eigenspace of the operators `K_y` with
eigenvalues `σ(y) q^⟨λ, y⟩`. -/
theorem signedWeightSpace_eq_iInf_eigenspace (σ : Multiplicative Y →* ℤˣ) (lam : X) :
    signedWeightSpace D q M σ lam =
      ⨅ y, End.eigenspace (DistribSMul.toLinearMap K M (k D q y))
        (((σ (.ofAdd y) : ℤ) : K) * q ^ D.pairing lam y) :=
  (rfl)

/-- The defining property of `M_(λ,σ)`. -/
@[simp]
theorem mem_signedWeightSpace {m : M} : m ∈ signedWeightSpace D q M σ lam ↔
    ∀ y, k D q y • m = (((σ (.ofAdd y) : ℤ) : K) * q ^ D.pairing lam y) • m := by
  simp only [signedWeightSpace_eq_iInf_eigenspace, Submodule.mem_iInf, End.mem_eigenspace_iff,
    DistribSMul.toLinearMap_apply]

/-- `Eᵢ` raises weights by `αᵢ` and preserves the sign: `Eᵢ M_(λ,σ) ⊆ M_(λ+αᵢ,σ)`. -/
theorem e_smul_mem_signedWeightSpace {m : M} (hm : m ∈ signedWeightSpace D q M σ lam) (i : ι) :
    e D q i • m ∈ signedWeightSpace D q M σ (lam + D.root i) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  refine mem_signedWeightSpace.mpr fun y => ?_
  rw [← mul_smul, k_mul_e, smul_assoc, mul_smul, mem_signedWeightSpace.mp hm y,
    smul_comm (e D q i), smul_smul]
  simp only [map_add, LinearMap.add_apply, zpow_add₀ hq]
  congr 1
  ring

/-- `Fᵢ` lowers weights by `αᵢ` and preserves the sign: `Fᵢ M_(λ,σ) ⊆ M_(λ-αᵢ,σ)`. -/
theorem f_smul_mem_signedWeightSpace {m : M} (hm : m ∈ signedWeightSpace D q M σ lam) (i : ι) :
    f D q i • m ∈ signedWeightSpace D q M σ (lam - D.root i) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  refine mem_signedWeightSpace.mpr fun y => ?_
  rw [← mul_smul, k_mul_f, smul_assoc, mul_smul, mem_signedWeightSpace.mp hm y,
    smul_comm (f D q i), smul_smul]
  simp only [map_sub, LinearMap.sub_apply, zpow_sub₀ hq, zpow_neg]
  congr 1
  ring

/-- `K_y` preserves the signed weight spaces. -/
theorem k_smul_mem_signedWeightSpace {m : M} (hm : m ∈ signedWeightSpace D q M σ lam) (y : Y) :
    k D q y • m ∈ signedWeightSpace D q M σ lam := by
  rw [mem_signedWeightSpace.mp hm y]
  exact Submodule.smul_mem _ _ hm

/-- The defining property of a signed module. -/
theorem isSignedWeightModule_iff :
    IsSignedWeightModule D q M σ ↔ ⨆ lam : X, signedWeightSpace D q M σ lam = ⊤ :=
  Iff.rfl

/-- The signed weight spaces for the trivial character are the type-1 weight spaces. -/
@[simp]
theorem signedWeightSpace_one : signedWeightSpace D q M 1 lam = weightSpace D q M lam := by
  ext m
  simp

/-- The signed modules for the trivial character are the type-1 weight modules. -/
@[simp]
theorem isSignedWeightModule_one :
    IsSignedWeightModule D q M 1 ↔ IsTypeOneWeightModule D q M := by
  simp [isSignedWeightModule_iff, isTypeOneWeightModule_iff]

/-- A `U`-linear map preserves signed weight spaces. -/
theorem map_mem_signedWeightSpace {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
    (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) {m : M}
    (hm : m ∈ signedWeightSpace D q M σ lam) : g m ∈ signedWeightSpace D q N σ lam :=
  mem_signedWeightSpace.mpr fun y => by
    rw [← map_smul, mem_signedWeightSpace.mp hm y, g.map_smul_of_tower]

/-- The image of a signed module under a surjective `U`-linear map is signed of the same sign. -/
theorem IsSignedWeightModule.of_surjective {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
    (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) (hg : Function.Surjective g)
    (h : IsSignedWeightModule D q M σ) : IsSignedWeightModule D q N σ := by
  have hg' : Function.Surjective (g.restrictScalars K) := by
    simpa only [LinearMap.coe_restrictScalars] using hg
  rw [isSignedWeightModule_iff, eq_top_iff, ← LinearMap.range_eq_top.mpr hg',
    LinearMap.range_eq_map, ← isSignedWeightModule_iff.mp h, Submodule.map_iSup]
  refine iSup_mono fun lam => Submodule.map_le_iff_le_comap.mpr fun m hm => ?_
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply]
  exact map_mem_signedWeightSpace g hm

/-- `U`-isomorphic modules are signed of the same sign. -/
theorem isSignedWeightModule_congr {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
    (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] N) :
    IsSignedWeightModule D q M σ ↔ IsSignedWeightModule D q N σ :=
  ⟨.of_surjective g.toLinearMap g.surjective, .of_surjective g.symm.toLinearMap g.symm.surjective⟩

end Basic

/-! ### The pullback along the sign twist -/

section Twist

variable (σ τ : Multiplicative Y →* ℤˣ)

/-- The **sign twist** of a `U`-module `M`: the same vector space, with `U` acting through the
automorphism `τ_σ`. -/
def SignTwist (_D : CartanDatum ι X Y) (_q : K) (_σ : Multiplicative Y →* ℤˣ) (M : Type*) :
    Type _ :=
  M

variable (M : Type*) [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]

noncomputable instance : AddCommGroup (SignTwist D q σ M) := inferInstanceAs (AddCommGroup M)

noncomputable instance : Module K (SignTwist D q σ M) := inferInstanceAs (Module K M)

/-- `U` acts on the sign twist through `τ_σ`. -/
@[no_expose]
noncomputable instance : Module (QuantizedEnvelopingAlgebra D q) (SignTwist D q σ M) :=
  Module.compHom M (signTwist D q σ).toRingEquiv.toRingHom

/-- The identity map from `M` to its sign twist, which is `K`-linear. -/
noncomputable def toSignTwist : M ≃ₗ[K] SignTwist D q σ M := LinearEquiv.refl K M

variable {M}

/-- `U` acts on the sign twist through `τ_σ`. -/
theorem smul_toSignTwist (u : QuantizedEnvelopingAlgebra D q) (m : M) :
    u • toSignTwist D q σ M m = toSignTwist D q σ M (signTwist D q σ u • m) :=
  (rfl)

@[simp] theorem e_smul_toSignTwist [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] (i : ι)
    (m : M) : e D q i • toSignTwist D q σ M m =
      toSignTwist D q σ M (((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K) • e D q i • m) := by
  rw [smul_toSignTwist, signTwist_e, smul_assoc]

@[simp] theorem f_smul_toSignTwist (i : ι) (m : M) :
    f D q i • toSignTwist D q σ M m = toSignTwist D q σ M (f D q i • m) := by
  rw [smul_toSignTwist, signTwist_f]

@[simp] theorem k_smul_toSignTwist [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] (y : Y)
    (m : M) : k D q y • toSignTwist D q σ M m =
      toSignTwist D q σ M (((σ (.ofAdd y) : ℤ) : K) • k D q y • m) := by
  rw [smul_toSignTwist, signTwist_k, smul_assoc]

variable (M) in
/-- The identity map from the sign twist of `M` to `M`, as an equivalence that is semilinear for
`τ_σ`. Its inverse is `toSignTwist`, and `M` need not be given as a `K`-module. -/
noncomputable def ofSignTwist : SignTwist D q σ M ≃ₛₗ[
    (signTwist D q σ : QuantizedEnvelopingAlgebra D q →+* QuantizedEnvelopingAlgebra D q)] M :=
  -- `SignTwist D q σ M` and the restriction of scalars of `M` along `f` are both `M` by definition,
  -- and on both of them `u` acts as `f u` does on `M` (`Module.compHom`). Also by definition,
  -- `RingHomInvPair.toRingEquiv f f`, coerced to a ring homomorphism, is `f = signTwist D q σ`. No
  -- lemma rewrites one of the two types into the other, so we rely on unfolding here.
  let f : QuantizedEnvelopingAlgebra D q →+* QuantizedEnvelopingAlgebra D q := signTwist D q σ
  (RingHomInvPair.toRingEquiv f f).restrictScalarsSemilinearEquiv
    (ModuleCat.of (QuantizedEnvelopingAlgebra D q) M)

@[simp]
theorem ofSignTwist_toSignTwist (m : M) :
    ofSignTwist D q σ M (toSignTwist D q σ M m) = m := by
  -- The lemma is on the restriction of scalars of `M` along `f`, which has the same carrier and
  -- the same action as `SignTwist D q σ M` by definition (see `ofSignTwist`), and `toSignTwist` is
  -- the identity of `M`. Its left-hand side does not occur in the goal as stated, so we use
  -- `exact`, which unfolds these definitions, and not a rewrite.
  let f : QuantizedEnvelopingAlgebra D q →+* QuantizedEnvelopingAlgebra D q := signTwist D q σ
  exact RingEquiv.restrictScalarsSemilinearEquiv_apply (RingHomInvPair.toRingEquiv f f)
    (ModuleCat.of (QuantizedEnvelopingAlgebra D q) M) m

@[simp]
theorem ofSignTwist_symm_apply (m : M) :
    (ofSignTwist D q σ M).symm m = toSignTwist D q σ M m := by
  -- The lemma is on the restriction of scalars of `M` along `f`, which has the same carrier and
  -- the same action as `SignTwist D q σ M` by definition (see `ofSignTwist`), and `toSignTwist` is
  -- the identity of `M`. Its left-hand side does not occur in the goal as stated, so we use
  -- `exact`, which unfolds these definitions, and not a rewrite.
  let f : QuantizedEnvelopingAlgebra D q →+* QuantizedEnvelopingAlgebra D q := signTwist D q σ
  exact RingEquiv.restrictScalarsSemilinearEquiv_symm_apply (RingHomInvPair.toRingEquiv f f)
    (ModuleCat.of (QuantizedEnvelopingAlgebra D q) M) m

@[simp]
theorem toSignTwist_ofSignTwist (m : SignTwist D q σ M) :
    toSignTwist D q σ M (ofSignTwist D q σ M m) = m := by
  rw [← ofSignTwist_symm_apply, LinearEquiv.symm_apply_apply]

omit [Module K M] in
/-- `ofSignTwist` is semilinear for `τ_σ`. -/
@[simp]
theorem ofSignTwist_smul (u : QuantizedEnvelopingAlgebra D q) (m : SignTwist D q σ M) :
    ofSignTwist D q σ M (u • m) = signTwist D q σ u • ofSignTwist D q σ M m :=
  (ofSignTwist D q σ M).map_smulₛₗ u m

/-- `ofSignTwist` commutes with the scalars `c ∈ K`. For `c ∈ U` see `ofSignTwist_smul`. -/
@[simp]
theorem ofSignTwist_scalar_smul (c : K) (m : SignTwist D q σ M) :
    ofSignTwist D q σ M (c • m) = c • ofSignTwist D q σ M m := by
  obtain ⟨m, rfl⟩ := (toSignTwist D q σ M).surjective m
  rw [← map_smul, ofSignTwist_toSignTwist, ofSignTwist_toSignTwist]

omit [Module K M] in
/-- The inverse of `ofSignTwist` is semilinear for `τ_σ`. -/
theorem ofSignTwist_symm_smul (u : QuantizedEnvelopingAlgebra D q) (m : M) :
    (ofSignTwist D q σ M).symm (u • m) = signTwist D q σ u • (ofSignTwist D q σ M).symm m :=
  (ofSignTwist D q σ M).symm.map_smulₛₗ u m

variable [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

instance : IsScalarTower K (QuantizedEnvelopingAlgebra D q) (SignTwist D q σ M) where
  smul_assoc c u m := by
    obtain ⟨m, rfl⟩ := (toSignTwist D q σ M).surjective m
    rw [smul_toSignTwist, smul_toSignTwist, map_smul (signTwist D q σ), smul_assoc,
      map_smul (toSignTwist D q σ M)]

/-- A vector has sign `τ` and weight `λ` in the twist by `σ` if and only if it has sign `στ` and
weight `λ` in the original module. -/
theorem toSignTwist_mem_signedWeightSpace_iff {lam : X} {m : M} :
    toSignTwist D q σ M m ∈ signedWeightSpace D q (SignTwist D q σ M) τ lam ↔
      m ∈ signedWeightSpace D q M (σ * τ) lam := by
  simp only [mem_signedWeightSpace, k_smul_toSignTwist, ← map_smul,
    (toSignTwist D q σ M).injective.eq_iff, mul_apply, Units.val_mul, Int.cast_mul,
    mul_assoc]
  refine forall_congr' fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · rw [mul_smul, ← hy, smul_smul, Int.cast_units_mul_self, one_smul]
  · rw [hy, smul_smul, ← mul_assoc, Int.cast_units_mul_self, one_mul]

/-- The signed weight spaces of the twist by `σ` are those of `M`, with the signs multiplied by
`σ`. -/
theorem map_toSignTwist_signedWeightSpace (lam : X) :
    (signedWeightSpace D q M (σ * τ) lam).map (toSignTwist D q σ M).toLinearMap =
      signedWeightSpace D q (SignTwist D q σ M) τ lam := by
  ext m
  obtain ⟨m, rfl⟩ := (toSignTwist D q σ M).surjective m
  rw [toSignTwist_mem_signedWeightSpace_iff]
  exact (Submodule.mem_map_equiv _ (e := toSignTwist D q σ M)).trans (by simp)

variable {σ τ}

/-- The twist of `M` by `σ` is signed of sign `τ` if and only if `M` is signed of sign `στ`. -/
@[simp]
theorem isSignedWeightModule_signTwist_iff :
    IsSignedWeightModule D q (SignTwist D q σ M) τ ↔ IsSignedWeightModule D q M (σ * τ) := by
  simp_rw [isSignedWeightModule_iff, ← map_toSignTwist_signedWeightSpace, ← Submodule.map_iSup]
  exact map_eq_top_iff (Submodule.orderIsoMapComap (toSignTwist D q σ M))

/-- The twist of `M` by `σ` is signed of sign `σ` if and only if `M` is a type-1 weight module. -/
theorem isSignedWeightModule_signTwist_self_iff :
    IsSignedWeightModule D q (SignTwist D q σ M) σ ↔ IsTypeOneWeightModule D q M := by
  rw [isSignedWeightModule_signTwist_iff, MonoidHom.intUnits_mul_self, isSignedWeightModule_one]

/-- The twist of `M` by `σ` is a type-1 weight module if and only if `M` is signed of sign `σ`. -/
@[simp]
theorem isTypeOneWeightModule_signTwist_iff :
    IsTypeOneWeightModule D q (SignTwist D q σ M) ↔ IsSignedWeightModule D q M σ := by
  rw [← isSignedWeightModule_one, isSignedWeightModule_signTwist_iff, mul_one]

end Twist

/-! ### Isomorphisms of sign twists -/

section TwistEquiv

variable {D q} (σ : Multiplicative Y →* ℤˣ) {M N : Type*}
  [AddCommGroup M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [AddCommGroup N] [Module (QuantizedEnvelopingAlgebra D q) N]

/-- The sign twist of a module is simple if and only if the module is. -/
@[simp]
theorem isSimpleModule_signTwist_iff :
    IsSimpleModule (QuantizedEnvelopingAlgebra D q) (SignTwist D q σ M) ↔
      IsSimpleModule (QuantizedEnvelopingAlgebra D q) M :=
  LinearMap.isSimpleModule_iff_of_bijective (ofSignTwist D q σ M).toLinearMap
    (ofSignTwist D q σ M).bijective

/-- The sign twist of a module is semisimple if and only if the module is. -/
@[simp]
theorem isSemisimpleModule_signTwist_iff :
    IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) (SignTwist D q σ M) ↔
      IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M :=
  LinearMap.isSemisimpleModule_iff_of_bijective (ofSignTwist D q σ M).toLinearMap
    (ofSignTwist D q σ M).bijective

instance [Module K M] [Module.Finite K M] : Module.Finite K (SignTwist D q σ M) :=
  .equiv (toSignTwist D q σ M)

/-- The sign twist of an isomorphism of modules. -/
noncomputable def signTwistCongr (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] N) :
    SignTwist D q σ M ≃ₗ[QuantizedEnvelopingAlgebra D q] SignTwist D q σ N :=
  ((ofSignTwist D q σ M).trans g).trans (ofSignTwist D q σ N).symm

@[simp]
theorem signTwistCongr_apply (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] N) (m : SignTwist D q σ M) :
    signTwistCongr σ g m = (ofSignTwist D q σ N).symm (g (ofSignTwist D q σ M m)) :=
  (rfl)

@[simp]
theorem signTwistCongr_symm_apply (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] N)
    (n : SignTwist D q σ N) :
    (signTwistCongr σ g).symm n = (ofSignTwist D q σ M).symm (g.symm (ofSignTwist D q σ N n)) :=
  (rfl)

variable (D q M) in
/-- The sign twist is an involution: `k_σ ⊗ (k_σ ⊗ M) ≃ M`. -/
noncomputable def signTwistSignTwistEquiv :
    SignTwist D q σ (SignTwist D q σ M) ≃ₗ[QuantizedEnvelopingAlgebra D q] M :=
  (ofSignTwist D q σ (SignTwist D q σ M)).trans (ofSignTwist D q σ M)

@[simp]
theorem signTwistSignTwistEquiv_apply (m : SignTwist D q σ (SignTwist D q σ M)) :
    signTwistSignTwistEquiv D q σ M m = ofSignTwist D q σ M (ofSignTwist D q σ _ m) :=
  (rfl)

@[simp]
theorem signTwistSignTwistEquiv_symm_apply (m : M) :
    (signTwistSignTwistEquiv D q σ M).symm m =
      (ofSignTwist D q σ _).symm ((ofSignTwist D q σ M).symm m) :=
  (rfl)

variable (D q M) in
/-- The twist by the trivial character is `M`. -/
noncomputable def signTwistOneEquiv :
    SignTwist D q 1 M ≃ₗ[QuantizedEnvelopingAlgebra D q] M where
  __ := (ofSignTwist D q 1 M).toAddEquiv
  map_smul' u m := by simp

@[simp]
theorem signTwistOneEquiv_apply (m : SignTwist D q 1 M) :
    signTwistOneEquiv D q M m = ofSignTwist D q 1 M m :=
  (rfl)

@[simp]
theorem signTwistOneEquiv_symm_apply (m : M) :
    (signTwistOneEquiv D q M).symm m = (ofSignTwist D q 1 M).symm m :=
  (rfl)

variable {σ} {τ : Multiplicative Y →* ℤˣ}

variable (M) in
/-- The twists of `M` by two characters with the same values in the field are isomorphic. In
characteristic two this applies to all pairs of characters. -/
noncomputable def signTwistEquivOfCastEq
    (h : ∀ y, ((σ (.ofAdd y) : ℤ) : K) = ((τ (.ofAdd y) : ℤ) : K)) :
    SignTwist D q σ M ≃ₗ[QuantizedEnvelopingAlgebra D q] SignTwist D q τ M where
  __ := (ofSignTwist D q σ M).toAddEquiv.trans (ofSignTwist D q τ M).symm.toAddEquiv
  map_smul' u m := by
    have hστ : signTwist D q σ = signTwist D q τ :=
      AlgEquiv.coe_toAlgHom_injective <| hom_ext (by simp [h]) (by simp) (by simp [h])
    simp [ofSignTwist_smul, ofSignTwist_symm_smul, hστ]

@[simp]
theorem signTwistEquivOfCastEq_apply
    (h : ∀ y, ((σ (.ofAdd y) : ℤ) : K) = ((τ (.ofAdd y) : ℤ) : K)) (m : SignTwist D q σ M) :
    signTwistEquivOfCastEq M h m = (ofSignTwist D q τ M).symm (ofSignTwist D q σ M m) :=
  (rfl)

@[simp]
theorem signTwistEquivOfCastEq_symm_apply
    (h : ∀ y, ((σ (.ofAdd y) : ℤ) : K) = ((τ (.ofAdd y) : ℤ) : K)) (m : SignTwist D q τ M) :
    (signTwistEquivOfCastEq M h).symm m = (ofSignTwist D q σ M).symm (ofSignTwist D q τ M m) :=
  (rfl)

end TwistEquiv

/-! ### The one-dimensional module `k_σ` and the tensor product with it -/

section Tensor

variable (σ : Multiplicative Y →* ℤˣ)

/-- The one-dimensional module `k_σ`: every `Eᵢ` and `Fᵢ` acts by `0`, and `K_y` by `σ(y)`. -/
def SignModule (_D : CartanDatum ι X Y) (_q : K) (_σ : Multiplicative Y →* ℤˣ) : Type _ := K

noncomputable instance : AddCommGroup (SignModule D q σ) := inferInstanceAs (AddCommGroup K)

noncomputable instance : Module K (SignModule D q σ) := inferInstanceAs (Module K K)

/-- `U` acts on `k_σ` through the sign character. -/
@[no_expose]
noncomputable instance : Module (QuantizedEnvelopingAlgebra D q) (SignModule D q σ) :=
  Module.compHom K (signCharacter D q σ).toRingHom

/-- The identity map from `K` to `k_σ`, which is `K`-linear. -/
noncomputable def toSignModule : K ≃ₗ[K] SignModule D q σ := LinearEquiv.refl K K

/-- `U` acts on `k_σ` through the sign character. -/
@[simp]
theorem smul_toSignModule (u : QuantizedEnvelopingAlgebra D q) (c : K) :
    u • toSignModule D q σ c = toSignModule D q σ (signCharacter D q σ u * c) :=
  (rfl)

instance : IsScalarTower K (QuantizedEnvelopingAlgebra D q) (SignModule D q σ) where
  smul_assoc c u m := by
    obtain ⟨m, rfl⟩ := (toSignModule D q σ).surjective m
    rw [smul_toSignModule, smul_toSignModule, map_smul, smul_mul_assoc, map_smul]

omit [DecidableEq ι] in
/-- `k_σ` is one-dimensional. -/
theorem finrank_signModule : finrank K (SignModule D q σ) = 1 := by
  rw [← (toSignModule D q σ).finrank_eq, finrank_self]

/-- All of `k_σ` has weight `0` and sign `σ`. -/
@[simp]
theorem signedWeightSpace_signModule_zero :
    signedWeightSpace D q (SignModule D q σ) σ 0 = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun m => mem_signedWeightSpace.mpr fun y => ?_
  obtain ⟨m, rfl⟩ := (toSignModule D q σ).surjective m
  simp [← smul_eq_mul]

/-- `k_σ` is a signed module of sign `σ`. -/
theorem isSignedWeightModule_signModule : IsSignedWeightModule D q (SignModule D q σ) σ :=
  isSignedWeightModule_iff.mpr <| eq_top_iff.mpr <|
    (signedWeightSpace_signModule_zero D q σ).ge.trans (le_iSup _ (0 : X))

variable (M : Type*) [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- The `K`-linear equivalence underlying `signTwistTensorEquiv`. -/
private noncomputable def signTwistTensorAux :
    BialgebraModule.Tensor K (QuantizedEnvelopingAlgebra D q) (SignModule D q σ) M ≃ₗ[K]
      SignTwist D q σ M :=
  (BialgebraModule.tensorEquiv K (QuantizedEnvelopingAlgebra D q) (SignModule D q σ) M).trans <|
    (TensorProduct.congr (toSignModule D q σ).symm (LinearEquiv.refl K M)).trans <|
      (TensorProduct.lid K M).trans (toSignTwist D q σ M)

private theorem signTwistTensorAux_tmul (c : K) (m : M) :
    signTwistTensorAux D q σ M (BialgebraModule.tmul K _ (toSignModule D q σ c) m) =
      toSignTwist D q σ M (c • m) := by
  simp [signTwistTensorAux]

private theorem signTwistTensorAux_smul (u : QuantizedEnvelopingAlgebra D q)
    (x : BialgebraModule.Tensor K (QuantizedEnvelopingAlgebra D q) (SignModule D q σ) M) :
    signTwistTensorAux D q σ M (u • x) = u • signTwistTensorAux D q σ M x := by
  induction x using BialgebraModule.Tensor.inductionOn with
  | hadd x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | htmul c m =>
    obtain ⟨c, rfl⟩ := (toSignModule D q σ).surjective c
    have h𝓡 := (Coalgebra.Repr.arbitrary K u).eq
    rw [bialgebra_comul] at h𝓡
    rw [BialgebraModule.smul_tmul_eq_sum (Coalgebra.Repr.arbitrary K u), signTwistTensorAux_tmul,
      smul_toSignTwist, signTwist_apply_eq_lid]
    simp only [AlgHom.toLinearMap_apply] at h𝓡
    simp only [← h𝓡, map_sum, smul_toSignModule, signTwistTensorAux_tmul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_smul, smul_comm c]

/-- The pullback of `M` along the sign twist `τ_σ` is the tensor product `k_σ ⊗ M`. -/
noncomputable def signTwistTensorEquiv :
    BialgebraModule.Tensor K (QuantizedEnvelopingAlgebra D q) (SignModule D q σ) M
      ≃ₗ[QuantizedEnvelopingAlgebra D q] SignTwist D q σ M where
  __ := signTwistTensorAux D q σ M
  map_smul' := signTwistTensorAux_smul D q σ M

variable {M}

@[simp] theorem signTwistTensorEquiv_tmul (c : K) (m : M) :
    signTwistTensorEquiv D q σ M (BialgebraModule.tmul K _ (toSignModule D q σ c) m) =
      toSignTwist D q σ M (c • m) :=
  signTwistTensorAux_tmul D q σ M c m

@[simp] theorem signTwistTensorEquiv_symm_toSignTwist (m : M) :
    (signTwistTensorEquiv D q σ M).symm (toSignTwist D q σ M m) =
      BialgebraModule.tmul K _ (toSignModule D q σ 1) m := by
  rw [LinearEquiv.symm_apply_eq, signTwistTensorEquiv_tmul, one_smul]

/-- The equivalence `k_σ ⊗ M ≃ M^σ` is natural in `M`. -/
theorem signTwistTensorEquiv_tensorMap {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
    (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N)
    (x : BialgebraModule.Tensor K (QuantizedEnvelopingAlgebra D q) (SignModule D q σ) M) :
    signTwistTensorEquiv D q σ N (BialgebraModule.tensorMap K _ LinearMap.id g x) =
      toSignTwist D q σ N (g ((toSignTwist D q σ M).symm (signTwistTensorEquiv D q σ M x))) := by
  induction x using BialgebraModule.Tensor.inductionOn with
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | htmul c m =>
    obtain ⟨c, rfl⟩ := (toSignModule D q σ).surjective c
    simp [g.map_smul_of_tower]

/-- If `M` is a type-1 weight module, then `k_σ ⊗ M` is signed of sign `σ`, and conversely. -/
theorem isSignedWeightModule_tensor_signModule_iff :
    IsSignedWeightModule D q
      (BialgebraModule.Tensor K (QuantizedEnvelopingAlgebra D q) (SignModule D q σ) M) σ ↔
      IsTypeOneWeightModule D q M :=
  (isSignedWeightModule_congr (signTwistTensorEquiv D q σ M)).trans
    (isSignedWeightModule_signTwist_self_iff D q)

end Tensor

/-! ### The equivalence of categories -/

section Category

open scoped ModuleCat

universe v

local notation "U" => QuantizedEnvelopingAlgebra D q

/-- The property of being a type-1 weight module, on the category of `U`-modules. -/
def typeOneProperty : ObjectProperty (ModuleCat.{v} (QuantizedEnvelopingAlgebra D q)) :=
  fun M => IsTypeOneWeightModule D q M

/-- The property of being a signed module of sign `σ`, on the category of `U`-modules. -/
def signedProperty (σ : Multiplicative Y →* ℤˣ) :
    ObjectProperty (ModuleCat.{v} (QuantizedEnvelopingAlgebra D q)) :=
  fun M => IsSignedWeightModule D q M σ

variable {D q}

/-- The defining property of `typeOneProperty`. -/
theorem typeOneProperty_iff (M : ModuleCat.{v} (QuantizedEnvelopingAlgebra D q)) :
    typeOneProperty D q M ↔ IsTypeOneWeightModule D q M := Iff.rfl

/-- The defining property of `signedProperty`. -/
theorem signedProperty_iff (σ : Multiplicative Y →* ℤˣ)
    (M : ModuleCat.{v} (QuantizedEnvelopingAlgebra D q)) :
    signedProperty D q σ M ↔ IsSignedWeightModule D q M σ := Iff.rfl

instance : (typeOneProperty.{v} D q).IsClosedUnderIsomorphisms where
  of_iso {_ _} e h := (isTypeOneWeightModule_congr (Iso.toLinearEquiv e)).mp h

instance (σ : Multiplicative Y →* ℤˣ) :
    (signedProperty.{v} D q σ).IsClosedUnderIsomorphisms where
  of_iso {_ _} e h := (isSignedWeightModule_congr (Iso.toLinearEquiv e)).mp h

variable (D q)

/-- Restriction of scalars along `τ_σ` gives the sign twist of a module. -/
noncomputable def signTwistRestrictScalarsEquiv (σ : Multiplicative Y →* ℤˣ)
    (M : ModuleCat.{v} (QuantizedEnvelopingAlgebra D q)) :
    SignTwist D q σ M ≃ₗ[QuantizedEnvelopingAlgebra D q]
      (ModuleCat.restrictScalars (signTwist D q σ : U →+* U)).obj M where
  __ := (toSignTwist D q σ M).symm.toAddEquiv
  map_smul' u m := by
    obtain ⟨m, rfl⟩ := (toSignTwist D q σ M).surjective m
    rw [smul_toSignTwist]
    exact (ModuleCat.restrictScalars.smul_def (M := M)
      (signTwist D q σ : U →+* U) u m).symm

/-- On underlying elements, `signTwistRestrictScalarsEquiv` is the identity of `M`. -/
@[simp]
theorem signTwistRestrictScalarsEquiv_toSignTwist (σ : Multiplicative Y →* ℤˣ)
    (M : ModuleCat.{v} (QuantizedEnvelopingAlgebra D q)) (m : M) :
    signTwistRestrictScalarsEquiv D q σ M (toSignTwist D q σ M m) = m :=
  (toSignTwist D q σ M).symm_apply_apply m

/-- On underlying elements, the inverse of `signTwistRestrictScalarsEquiv` is the identity
of `M`. -/
@[simp]
theorem signTwistRestrictScalarsEquiv_symm_apply (σ : Multiplicative Y →* ℤˣ)
    (M : ModuleCat.{v} (QuantizedEnvelopingAlgebra D q))
    (m : (ModuleCat.restrictScalars (signTwist D q σ : U →+* U)).obj M) :
    (signTwistRestrictScalarsEquiv D q σ M).symm m = toSignTwist D q σ M m :=
  (LinearEquiv.symm_apply_eq _).mpr (signTwistRestrictScalarsEquiv_toSignTwist D q σ M m).symm

/-- The pullback along the sign twist `τ_σ`, as an equivalence from the category of type-1 weight
modules to the category of signed modules of sign `σ`. -/
@[expose]
noncomputable def typeOneEquivalenceSigned (σ : Multiplicative Y →* ℤˣ) :
    (typeOneProperty.{v} D q).FullSubcategory ≌ (signedProperty.{v} D q σ).FullSubcategory :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (signTwist D q σ).toRingEquiv).congrFullSubcategory <| by
      ext M
      exact (isSignedWeightModule_congr (signTwistRestrictScalarsEquiv D q σ M)).symm.trans
        (isSignedWeightModule_signTwist_self_iff D q)

variable {D q}

/-- `typeOneEquivalenceSigned` sends `M` to its restriction of scalars along `τ_σ`. -/
@[simp]
theorem typeOneEquivalenceSigned_functor_obj_obj (σ : Multiplicative Y →* ℤˣ)
    (M : (typeOneProperty.{v} D q).FullSubcategory) :
    ((typeOneEquivalenceSigned D q σ).functor.obj M).obj =
      (ModuleCat.restrictScalars (signTwist D q σ : U →+* U)).obj M.obj :=
  rfl

/-- `typeOneEquivalenceSigned` is restriction of scalars along `τ_σ` on morphisms. -/
@[simp]
theorem typeOneEquivalenceSigned_functor_map_hom (σ : Multiplicative Y →* ℤˣ)
    {M N : (typeOneProperty.{v} D q).FullSubcategory} (g : M ⟶ N) :
    ((typeOneEquivalenceSigned D q σ).functor.map g).hom =
      (ModuleCat.restrictScalars (signTwist D q σ : U →+* U)).map g.hom :=
  rfl

/-- The inverse of `typeOneEquivalenceSigned` sends `M` to its restriction of scalars along the
inverse of `τ_σ`. -/
@[simp]
theorem typeOneEquivalenceSigned_inverse_obj_obj (σ : Multiplicative Y →* ℤˣ)
    (M : (signedProperty.{v} D q σ).FullSubcategory) :
    ((typeOneEquivalenceSigned D q σ).inverse.obj M).obj =
      (ModuleCat.restrictScalars ((signTwist D q σ).symm : U →+* U)).obj M.obj :=
  rfl

/-- The inverse of `typeOneEquivalenceSigned` is restriction of scalars along the inverse of `τ_σ`
on morphisms. -/
@[simp]
theorem typeOneEquivalenceSigned_inverse_map_hom (σ : Multiplicative Y →* ℤˣ)
    {M N : (signedProperty.{v} D q σ).FullSubcategory} (g : M ⟶ N) :
    ((typeOneEquivalenceSigned D q σ).inverse.map g).hom =
      (ModuleCat.restrictScalars ((signTwist D q σ).symm : U →+* U)).map g.hom :=
  rfl

end Category

/-! ### Local finiteness of the positive half on sign twists -/

section LocallyFinite

variable {D q} {σ : Multiplicative Y →* ℤˣ} {M : Type*} [AddCommGroup M]
  [Module (QuantizedEnvelopingAlgebra D q) M]

/-- The positive half acts locally finitely on the sign twist of a module on which it acts locally
finitely. -/
private theorem IsPositiveLocallyFinite.signTwist (σ : Multiplicative Y →* ℤˣ)
    (h : IsPositiveLocallyFinite D q M) : IsPositiveLocallyFinite D q (SignTwist D q σ M) := by
  refine isPositiveLocallyFinite_iff.mpr fun m =>
    (isPositiveLocallyFinite_iff.mp h (ofSignTwist D q σ M m)).subset fun γ ⟨x, hx, hxm⟩ =>
      ⟨_, halfScale_mem_halfGradedPiece _ _ (fun i => ((σ (.ofAdd (D.simpleTorus i)) : ℤ) : K)) hx,
        fun h0 => hxm ((ofSignTwist D q σ M).injective ?_)⟩
  rw [ofSignTwist_smul, signTwist_positiveHalf, h0, map_zero]

/-- The positive half acts locally finitely on the sign twist of a module if and only if it does so
on the module. -/
@[simp]
theorem isPositiveLocallyFinite_signTwist_iff :
    IsPositiveLocallyFinite D q (SignTwist D q σ M) ↔ IsPositiveLocallyFinite D q M := by
  let g := signTwistSignTwistEquiv D q σ M
  exact ⟨fun h => (h.signTwist σ).of_surjective g.toLinearMap g.surjective, .signTwist σ⟩

end LocallyFinite

/-! ### Uniqueness of the sign and the weight -/

section Unique

variable {D q}

omit [DecidableEq ι] in
/-- At a generic parameter, a weight `μ` for which every `q^⟨μ, y⟩` is a sign is zero. -/
theorem zpow_pairing_eq_units_iff {K : Type*} [DivisionRing K] {q : K}
    (hq : IsGenericQuantumParameter q) {mu : X} :
    (∀ y : Y, ∃ ε : ℤˣ, q ^ D.pairing mu y = ((ε : ℤ) : K)) ↔ mu = 0 := by
  refine ⟨fun h => ?_, by rintro rfl y; exact ⟨1, by simp⟩⟩
  refine (LinearMap.IsPerfPair.bijective_left D.pairing).injective (LinearMap.ext fun y => ?_)
  obtain ⟨ε, hε⟩ := h y
  have h2 : q ^ (D.pairing mu y * 2) = q ^ (0 : ℤ) := by
    rw [zpow_mul, hε, zpow_zero, zpow_two, Int.cast_units_mul_self]
  have := hq.zpow_injective h2
  simpa using this

omit [DecidableEq ι] in
/-- At a generic parameter in characteristic different from two, the character
`y ↦ σ(y) q^⟨λ, y⟩` of `Y` determines the sign `σ` and the weight `λ`. -/
theorem injective_sign_mul_zpow_pairing {K : Type*} [DivisionRing K] [NeZero (2 : K)] {q : K}
    (hq : IsGenericQuantumParameter q) :
    Function.Injective fun (p : (Multiplicative Y →* ℤˣ) × X) (y : Y) =>
      ((p.1 (.ofAdd y) : ℤ) : K) * q ^ D.pairing p.2 y := by
  rintro ⟨σ, a⟩ ⟨τ, b⟩ hab
  have h (y : Y) := hq.units_mul_zpow_inj.mp (congrFun hab y)
  refine Prod.ext (MonoidHom.ext fun y => (h y.toAdd).1) ?_
  exact (LinearMap.IsPerfPair.bijective_left D.pairing).injective
    (LinearMap.ext fun y => (h y).2)

omit [DecidableEq ι] in
/-- In characteristic two the character `y ↦ σ(y) q^⟨λ, y⟩` of `Y` does not determine the sign `σ`,
for any `q`, as soon as `Y` has a nontrivial character with values in `{±1}`. -/
theorem not_injective_sign_mul_zpow_pairing {K : Type*} [DivisionRing K] (h2 : (2 : K) = 0)
    (q : K) {σ : Multiplicative Y →* ℤˣ} (hσ : σ ≠ 1) :
    ¬ Function.Injective fun (p : (Multiplicative Y →* ℤˣ) × X) (y : Y) =>
      ((p.1 (.ofAdd y) : ℤ) : K) * q ^ D.pairing p.2 y := by
  intro h
  have key : ((σ, 0) : (Multiplicative Y →* ℤˣ) × X) = (1, 0) := by
    refine h (funext fun y => congrArg (· * _) ?_)
    rcases Int.units_eq_one_or (σ (.ofAdd y)) with hy | hy
    · simp [hy]
    · simp [hy, neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2]
  exact hσ (congrArg Prod.fst key)

omit [DecidableEq ι] in
/-- At a generic parameter, every multiplicative function `χ` on `Y` with values in `±q^ℤ` has the
form `y ↦ σ(y) q^⟨λ, y⟩` for a sign `σ` and a weight `λ`. The characteristic may be two; if it is
not, `σ` and `λ` are unique (`injective_sign_mul_zpow_pairing`). -/
theorem exists_eq_sign_mul_zpow_pairing {K : Type*} [DivisionRing K] {q : K}
    (hq : IsGenericQuantumParameter q) {χ : Y → K} (hadd : ∀ y z, χ (y + z) = χ y * χ z)
    (hχ : ∀ y, ∃ (ε : ℤˣ) (n : ℤ), χ y = ((ε : ℤ) : K) * q ^ n) :
    ∃ (σ : Multiplicative Y →* ℤˣ) (lam : X),
      ∀ y, χ y = ((σ (.ofAdd y) : ℤ) : K) * q ^ D.pairing lam y := by
  -- It suffices to choose signs and exponents that are additive in `y`.
  suffices h : ∃ (ε : Y → ℤˣ) (n : Y → ℤ), (∀ y z, ε (y + z) = ε y * ε z) ∧
      (∀ y z, n (y + z) = n y + n z) ∧ ∀ y, χ y = ((ε y : ℤ) : K) * q ^ n y by
    obtain ⟨ε, n, hε, hn, h⟩ := h
    obtain ⟨lam, hlam⟩ := (LinearMap.IsPerfPair.bijective_left D.pairing).surjective
      (AddMonoidHom.mk' n hn).toIntLinearMap
    refine ⟨MonoidHom.mk' (fun y => ε y.toAdd) fun _ _ => hε _ _, lam, fun y => ?_⟩
    rw [h y, hlam]
    simp only [MonoidHom.mk'_apply, toAdd_ofAdd, AddMonoidHom.coe_toIntLinearMap,
      AddMonoidHom.mk'_apply]
  choose ε n h using hχ
  by_cases h2 : (2 : K) = 0
  · -- In characteristic two every sign acts as `1`.
    have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    simp_rw [intCast_intUnits_eq_one, one_mul] at h
    exact ⟨1, n, fun _ _ => by simp, fun y z => hq.zpow_injective <| by
      beta_reduce
      rw [← h, hadd, h, h, zpow_add₀ hq.ne_zero], fun y => by simp [h y]⟩
  · have : NeZero (2 : K) := ⟨h2⟩
    have key (y z : Y) : ε (y + z) = ε y * ε z ∧ n (y + z) = n y + n z :=
      hq.units_mul_zpow_inj.mp <| by
        rw [← h, hadd, h, h, Units.val_mul, Int.cast_mul, zpow_add₀ hq.ne_zero]
        exact (Int.commute_cast _ _).mul_mul_mul_comm _ _
    exact ⟨ε, n, fun y z => (key y z).1, fun y z => (key y z).2, h⟩

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- At a generic parameter in characteristic different from two, the signed weight spaces of all
signs and all weights are independent. -/
theorem iSupIndep_signedWeightSpace [NeZero (2 : K)] (hq : IsGenericQuantumParameter q) :
    iSupIndep fun p : (Multiplicative Y →* ℤˣ) × X => signedWeightSpace D q M p.1 p.2 := by
  simp_rw [signedWeightSpace_eq_iInf_eigenspace]
  exact (iSupIndep_iInf_eigenspace _).comp (injective_sign_mul_zpow_pairing (D := D) hq)

/-- At a generic parameter, in any characteristic, the signed weight spaces for one sign are
independent. -/
theorem iSupIndep_signedWeightSpace_right (hq : IsGenericQuantumParameter q)
    (σ : Multiplicative Y →* ℤˣ) : iSupIndep (signedWeightSpace D q M σ) := by
  have h := iSupIndep_weightSpace (D := D) (M := SignTwist D q σ M) hq
  simp_rw [iSupIndep_def, ← signedWeightSpace_one, ← map_toSignTwist_signedWeightSpace, mul_one,
    ← iSupIndep_def] at h
  exact (iSupIndep_map_orderIso_iff (Submodule.orderIsoMapComap (toSignTwist D q σ M))).mp h

/-- At a generic parameter, a signed module is the direct sum of its signed weight spaces. -/
theorem IsSignedWeightModule.isInternal [DecidableEq X] (hq : IsGenericQuantumParameter q)
    {σ : Multiplicative Y →* ℤˣ} (h : IsSignedWeightModule D q M σ) :
    DirectSum.IsInternal (signedWeightSpace D q M σ) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_signedWeightSpace_right hq σ) (isSignedWeightModule_iff.mp h)

end Unique

end TauCeti.QuantizedEnvelopingAlgebra
