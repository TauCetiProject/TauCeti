/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Semilinear functoriality of exterior powers

For a homomorphism `a : R →+* R'` of commutative rings, an `a`-semilinear map `f : M →ₛₗ[a] M'`
induces an `a`-semilinear map `⋀ⁿ M → ⋀ⁿ M'`, `v₁ ∧ ⋯ ∧ vₙ ↦ f v₁ ∧ ⋯ ∧ f vₙ`. It is the
restriction to degree `n` of the ring homomorphism `ExteriorAlgebra.semilinearMap f`, and for
`a = id` it is Mathlib's `exteriorPower.map n f`. When `f` sends a basis to a basis, the induced map
sends the basis of wedges to the basis of wedges.

## Main definitions

* `exteriorPower.semilinearMap n f`: the map `⋀ⁿ M → ⋀ⁿ M'` induced by `f`.
-/

public section

namespace exteriorPower

variable {R R' R'' M M' M'' : Type*} [CommRing R] [CommRing R'] [CommRing R'']
  [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M''] [Module R M] [Module R' M']
  [Module R'' M''] {a : R →+* R'}

/-- The `a`-semilinear map `⋀ⁿ M → ⋀ⁿ M'`, `v₁ ∧ ⋯ ∧ vₙ ↦ f v₁ ∧ ⋯ ∧ f vₙ`, induced by an
`a`-semilinear map `f : M → M'`. -/
noncomputable def semilinearMap (n : ℕ) (f : M →ₛₗ[a] M') : ⋀[R]^n M →ₛₗ[a] ⋀[R']^n M' where
  toFun x := ⟨ExteriorAlgebra.semilinearMap f x,
    ExteriorAlgebra.semilinearMap_mem_exteriorPower f x.property⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

/-- In the exterior algebra, the induced map is `ExteriorAlgebra.semilinearMap f`. -/
@[simp]
theorem coe_semilinearMap (n : ℕ) (f : M →ₛₗ[a] M') (x : ⋀[R]^n M) :
    (semilinearMap n f x : ExteriorAlgebra R' M') = ExteriorAlgebra.semilinearMap f x :=
  (rfl)

/-- The induced map applies `f` to each factor of a wedge. -/
@[simp]
theorem semilinearMap_ιMulti (n : ℕ) (f : M →ₛₗ[a] M') (v : Fin n → M) :
    semilinearMap n f (ιMulti R n v) = ιMulti R' n (f ∘ v) :=
  Subtype.ext (by simp)

/-- For a linear map, the induced map is `exteriorPower.map`. -/
@[simp]
theorem semilinearMap_linearMap [Module R M'] (n : ℕ) (f : M →ₗ[R] M') :
    semilinearMap n f = map n f :=
  linearMap_ext (AlternatingMap.ext fun v ↦ by simp [Function.comp_def])

/-- The map induced by a composite is the composite of the induced maps. -/
theorem semilinearMap_comp {b : R' →+* R''} {c : R →+* R''} [RingHomCompTriple a b c] (n : ℕ)
    (g : M' →ₛₗ[b] M'') (f : M →ₛₗ[a] M') :
    semilinearMap n (g ∘ₛₗ f) = semilinearMap n g ∘ₛₗ semilinearMap n f :=
  LinearMap.ext fun x ↦ Subtype.ext (ExteriorAlgebra.semilinearMap_comp_apply g f x)

/-- In degree zero, the induced map is `a`. -/
@[simp]
theorem zeroEquiv_semilinearMap (f : M →ₛₗ[a] M') (x : ⋀[R]^0 M) :
    zeroEquiv R' M' (semilinearMap 0 f x) = a (zeroEquiv R M x) := by
  obtain ⟨r, rfl⟩ := (zeroEquiv R M).symm.surjective x
  simp [zeroEquiv_symm_apply]

/-- If `f` sends the basis `b` to the basis `b'`, the induced map sends the basis of wedges of `b`
to that of `b'`. -/
theorem semilinearMap_basis {ι : Type*} [LinearOrder ι] (n : ℕ) (f : M →ₛₗ[a] M')
    (b : Module.Basis ι R M) (b' : Module.Basis ι R' M') (h : ∀ i, f (b i) = b' i)
    (s : Set.powersetCard ι n) :
    semilinearMap n f (b.exteriorPower n s) = b'.exteriorPower n s := by
  simp [ιMulti_family, Function.comp_def, h]

/-- If `f` sends the basis `b` to the basis `b'`, the induced map acts on coordinates in the bases
of wedges by `a`. -/
theorem repr_semilinearMap_apply {ι : Type*} [LinearOrder ι] (n : ℕ) (f : M →ₛₗ[a] M')
    (b : Module.Basis ι R M) (b' : Module.Basis ι R' M') (h : ∀ i, f (b i) = b' i)
    (x : ⋀[R]^n M) (s : Set.powersetCard ι n) :
    (b'.exteriorPower n).repr (semilinearMap n f x) s = a ((b.exteriorPower n).repr x s) := by
  have hf : semilinearMap n f = (b.exteriorPower n).semilinearMap a (b'.exteriorPower n) :=
    (b.exteriorPower n).ext fun t ↦ (semilinearMap_basis n f b b' h t).trans
      (Module.Basis.semilinearMap_apply_self a _ _ t).symm
  rw [hf, Module.Basis.repr_semilinearMap_apply]

end exteriorPower
