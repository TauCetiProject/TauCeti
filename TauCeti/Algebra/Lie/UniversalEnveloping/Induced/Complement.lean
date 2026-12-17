/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition
import TauCeti.LinearAlgebra.TensorProduct.Balanced.IsTensorProduct

/-!
# Restricting an induced module to a complementary subalgebra

Let `A` and `H` be Lie subalgebras of a Lie algebra `L` over a commutative ring `R`, free over `R`
and complementary as submodules of `L`. For a left `U(H)`-module `W`, the induced module
`U(L) ⊗_{U(H)} W` restricts to `U(A)` as `U(A) ⊗ W`: by the Poincaré--Birkhoff--Witt theorem,
multiplication is a bijection `U(A) ⊗ U(H) → U(L)`, so the map `a ⊗ w ↦ a ⊗ w` is an equivalence
`U(A) ⊗ W ≃ U(L) ⊗_{U(H)} W` of left `U(A)`-modules. In particular the induced module is free over
`U(A)` whenever `W` is free over `R`, and a basis of `W` gives a basis of it.

For a semisimple Lie algebra, `H` a Borel subalgebra and `A` the opposite nilradical `n⁻`, this is
the freeness over `U(n⁻)` of the modules induced from the Borel subalgebra. For the module `W = R`
of a character of `H`, with the induced module presented as a quotient of `U(L)`, it is
`LieAlgebra.LieCharacter.cyclicEquivOfIsCompl`.

## Main definitions

* The action of `U(A)`, for a Lie subalgebra `A` of `L`, on an extension of scalars to `U(L)`.
* `LieSubalgebra.tensorEquivBalancedExtension`: the `U(A)`-linear equivalence
  `U(A) ⊗ W ≃ U(L) ⊗_{U(H)} W`.
* `LieSubalgebra.basisBalancedExtension`: the basis `1 ⊗ w i` of `U(L) ⊗_{U(H)} W` over `U(A)`
  given by a basis `w` of `W` over `R`.

## Main results

* `LieSubalgebra.free_balancedExtension_of_isCompl`: if `W` is free over `R`, then
  `U(L) ⊗_{U(H)} W` is free over `U(A)`.

## References

* J. Dixmier, *Enveloping Algebras*, §5.1.
* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §1.3.
-/

public section

open TauCeti TensorProduct

attribute [local instance low] BalancedExtension.moduleBase

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

section Restriction

variable {B P : Type*} [Ring B] [AddCommGroup P] [Module B P]
  {f : B →+* _root_.UniversalEnvelopingAlgebra R L}

/-- For a Lie subalgebra `A` of `L`, the action of `U(A)` on an extension of scalars to `U(L)`,
restricted from the action of `U(L)`. -/
noncomputable instance (A : LieSubalgebra R L) :
    Module (_root_.UniversalEnvelopingAlgebra R A) (BalancedExtension f P) :=
  Module.compHom (BalancedExtension f P) (UniversalEnvelopingAlgebra.map R A.incl).toRingHom

/-- The restricted action of `U(A)` is the action of the image in `U(L)`. -/
@[simp]
theorem smul_balancedExtension (A : LieSubalgebra R L)
    (a : _root_.UniversalEnvelopingAlgebra R A) (x : BalancedExtension f P) :
    a • x = UniversalEnvelopingAlgebra.map R A.incl a • x :=
  (rfl)

/-- The restricted action of `U(A)` is compatible with the `R`-action, so `U(A)`-linear maps
restrict scalars to `R`. -/
instance (A : LieSubalgebra R L) :
    IsScalarTower R (_root_.UniversalEnvelopingAlgebra R A) (BalancedExtension f P) :=
  (UniversalEnvelopingAlgebra.map R A.incl).isScalarTower_compHom (M := BalancedExtension f P)

end Restriction

variable {A H : LieSubalgebra R L}

local notation "UA" => _root_.UniversalEnvelopingAlgebra R A
local notation "UH" => _root_.UniversalEnvelopingAlgebra R H
local notation "Φ" => RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map R H.incl)

variable {W : Type*} [AddCommGroup W] [Module R W]
  [Module (_root_.UniversalEnvelopingAlgebra R H) W]
  [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R H) W]
  (h : IsCompl (A : Submodule R L) (H : Submodule R L)) [Module.Free R A] [Module.Free R H]

variable (W) in
/-- **The restriction of an induced module to a complementary subalgebra.** Let `A` and `H` be Lie
subalgebras of `L`, free over `R` and complementary as submodules. For every left `U(H)`-module
`W`, the map `U(A) ⊗ W → U(L) ⊗_{U(H)} W`, `a ⊗ w ↦ a ⊗ w`, is an equivalence of left
`U(A)`-modules. -/
noncomputable def tensorEquivBalancedExtension : UA ⊗[R] W ≃ₗ[UA] BalancedExtension Φ W :=
  ((isTensorProduct_mul A H h).tensorEquivBalancedExtension W).toAddEquiv.toLinearEquiv fun a t ↦
    (isTensorProduct_mul A H h).tensorEquivBalancedExtension_smul
      (map_mul (UniversalEnvelopingAlgebra.map R A.incl) a) t

@[simp]
theorem tensorEquivBalancedExtension_tmul (a : UA) (w : W) :
    tensorEquivBalancedExtension W h (a ⊗ₜ w) =
      BalancedExtension.tmul Φ (UniversalEnvelopingAlgebra.map R A.incl a) w := by
  simp [tensorEquivBalancedExtension]

@[simp]
theorem tensorEquivBalancedExtension_symm_tmul (a : UA) (w : W) :
    (tensorEquivBalancedExtension W h).symm
      (BalancedExtension.tmul Φ (UniversalEnvelopingAlgebra.map R A.incl a) w) = a ⊗ₜ w := by
  rw [LinearEquiv.symm_apply_eq, tensorEquivBalancedExtension_tmul]

/-- The inverse equivalence sends `(a * b) ⊗ w`, for `a ∈ U(A)` and `b ∈ U(H)`, to `a ⊗ b • w`. -/
@[simp]
theorem tensorEquivBalancedExtension_symm_mul_tmul (a : UA) (b : UH) (w : W) :
    (tensorEquivBalancedExtension W h).symm (BalancedExtension.tmul Φ
      (UniversalEnvelopingAlgebra.map R A.incl a * UniversalEnvelopingAlgebra.map R H.incl b) w) =
      a ⊗ₜ (b • w) := by
  simpa [tensorEquivBalancedExtension] using
    (isTensorProduct_mul A H h).tensorEquivBalancedExtension_symm_mul_tmul a b w

/-- `tensorEquivBalancedExtension` is natural in the `U(H)`-module `W`. -/
theorem map_tensorEquivBalancedExtension {W' : Type*} [AddCommGroup W'] [Module R W']
    [Module UH W'] [IsScalarTower R UH W'] (φ : W →ₗ[UH] W') (t : UA ⊗[R] W) :
    BalancedExtension.map Φ φ (tensorEquivBalancedExtension W h t) =
      tensorEquivBalancedExtension W' h (LinearMap.lTensor UA (φ.restrictScalars R) t) := by
  simpa [tensorEquivBalancedExtension] using
    (isTensorProduct_mul A H h).map_tensorEquivBalancedExtension φ t

/-- A basis `w` of `W` over `R` gives the basis `1 ⊗ w i` of the induced module
`U(L) ⊗_{U(H)} W` over `U(A)`. -/
noncomputable def basisBalancedExtension {ι : Type*} (b : Module.Basis ι R W) :
    Module.Basis ι UA (BalancedExtension Φ W) :=
  (Algebra.TensorProduct.basis UA b).map (tensorEquivBalancedExtension W h)

@[simp]
theorem basisBalancedExtension_apply {ι : Type*} (b : Module.Basis ι R W) (i : ι) :
    basisBalancedExtension h b i = BalancedExtension.tmul Φ 1 (b i) := by
  simp [basisBalancedExtension]

include h in
/-- If `W` is free over `R`, the induced module `U(L) ⊗_{U(H)} W` is free over `U(A)`. -/
theorem free_balancedExtension_of_isCompl [Module.Free R W] :
    Module.Free UA (BalancedExtension Φ W) :=
  .of_equiv (tensorEquivBalancedExtension W h)

end LieSubalgebra
