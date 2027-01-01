/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Semilinear functoriality of exterior powers

For a homomorphism `a : R →+* R'` of commutative rings, an `a`-semilinear map `f : M →ₛₗ[a] M'`
induces an `a`-semilinear map `⋀ⁿ M → ⋀ⁿ M'`, `v₁ ∧ ⋯ ∧ vₙ ↦ f v₁ ∧ ⋯ ∧ f vₙ`. It is the
restriction to degree `n` of the ring homomorphism `ExteriorAlgebra.semilinearMap f`, and for
`a = id` it is Mathlib's `exteriorPower.map n f`. When `f` sends a basis to a basis, the induced map
sends the basis of wedges to the basis of wedges.

## Main declarations

* `exteriorPower.semilinearMap n f`: the map `⋀ⁿ M → ⋀ⁿ M'` induced by `f`.
* `exteriorPower.semilinearEquiv n e`: the equivalence `⋀ⁿ M ≃ ⋀ⁿ M'` induced by a semilinear
  equivalence `e`. For a linear equivalence it is `LinearEquiv.exteriorPower`.
* `exteriorPower.iterate_semilinearMap_ιMulti_family_eq_prod_smul` computes the action on
  wedges when an iterate of a semilinear endomorphism scales each vector of a family.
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

section Equiv

variable {a' : R' →+* R} [RingHomInvPair a a'] [RingHomInvPair a' a]

/-- The `a`-semilinear equivalence `⋀ⁿ M ≃ ⋀ⁿ M'` induced by an `a`-semilinear equivalence
`e : M ≃ M'`. Its inverse is induced by `e.symm`. -/
noncomputable def semilinearEquiv (n : ℕ) (e : M ≃ₛₗ[a] M') : ⋀[R]^n M ≃ₛₗ[a] ⋀[R']^n M' :=
  .ofLinearMap (semilinearMap n e.toLinearMap) (semilinearMap n e.symm.toLinearMap)
    (by rw [← semilinearMap_comp, LinearEquiv.comp_symm, semilinearMap_linearMap, map_id])
    (by rw [← semilinearMap_comp, LinearEquiv.symm_comp, semilinearMap_linearMap, map_id])

/-- The semilinear map underlying the equivalence induced by `e` is the map induced by `e`. -/
@[simp]
theorem semilinearEquiv_toLinearMap (n : ℕ) (e : M ≃ₛₗ[a] M') :
    (semilinearEquiv n e).toLinearMap = semilinearMap n e.toLinearMap :=
  (rfl)

/-- The equivalence induced by `e` acts as the map induced by `e`. -/
@[simp]
theorem semilinearEquiv_apply (n : ℕ) (e : M ≃ₛₗ[a] M') (x : ⋀[R]^n M) :
    semilinearEquiv n e x = semilinearMap n e.toLinearMap x :=
  (rfl)

/-- The inverse of the equivalence induced by `e` is induced by `e.symm`. -/
@[simp]
theorem semilinearEquiv_symm (n : ℕ) (e : M ≃ₛₗ[a] M') :
    (semilinearEquiv n e).symm = semilinearEquiv n e.symm :=
  (rfl)

/-- The map induced by `e` is a left inverse of the map induced by `e.symm`. -/
@[simp]
theorem semilinearMap_semilinearMap_symm_apply (n : ℕ) (e : M ≃ₛₗ[a] M') (x : ⋀[R']^n M') :
    semilinearMap n e.toLinearMap (semilinearMap n e.symm.toLinearMap x) = x :=
  (semilinearEquiv n e).apply_symm_apply x

/-- The map induced by `e.symm` is a left inverse of the map induced by `e`. -/
@[simp]
theorem semilinearMap_symm_semilinearMap_apply (n : ℕ) (e : M ≃ₛₗ[a] M') (x : ⋀[R]^n M) :
    semilinearMap n e.symm.toLinearMap (semilinearMap n e.toLinearMap x) = x :=
  (semilinearEquiv n e).symm_apply_apply x

/-- For a linear equivalence, the induced equivalence is `LinearEquiv.exteriorPower`. -/
@[simp]
theorem semilinearEquiv_linearEquiv [Module R M'] (n : ℕ) (e : M ≃ₗ[R] M') :
    semilinearEquiv n e = e.exteriorPower n :=
  LinearEquiv.toLinearMap_injective (semilinearMap_linearMap n e.toLinearMap)

/-- The equivalence induced by a composite is the composite of the induced equivalences. -/
theorem semilinearEquiv_trans {b : R' →+* R''} {b' : R'' →+* R'} {c : R →+* R''} {c' : R'' →+* R}
    [RingHomInvPair b b'] [RingHomInvPair b' b] [RingHomInvPair c c'] [RingHomInvPair c' c]
    [RingHomCompTriple a b c] [RingHomCompTriple b' a' c'] (n : ℕ) (e : M ≃ₛₗ[a] M')
    (e' : M' ≃ₛₗ[b] M'') :
    semilinearEquiv n (e.trans e') = (semilinearEquiv n e).trans (semilinearEquiv n e') :=
  LinearEquiv.toLinearMap_injective (semilinearMap_comp n e'.toLinearMap e.toLinearMap)

end Equiv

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

/-- If the `r`-th iterate of `Φ` scales each vector `v i` by `d i`, the same iterate of the
induced map scales each wedge of this family by the product of the selected scalars. -/
theorem iterate_semilinearMap_ιMulti_family_eq_prod_smul {ι : Type*} [LinearOrder ι]
    {σ : R →+* R} {Φ : M →ₛₗ[σ] M}
    {r : ℕ} {d : ι → R} {v : ι → M} (hv : ∀ i, Φ^[r] (v i) = d i • v i) {k : ℕ}
    (s : Set.powersetCard ι k) :
    (semilinearMap k Φ)^[r] (ιMulti_family R k v s) =
      (∏ i ∈ s.val, d i) • ιMulti_family R k v s := by
  have hw : Function.Semiconj (fun u : ι → M ↦ ιMulti_family R k u s)
      (Pi.map fun _ ↦ ⇑Φ) (semilinearMap k Φ) := by
    intro u
    simp only [ιMulti_family, semilinearMap_ιMulti, Function.comp_def, Pi.map_apply]
  have h : Pi.map (fun _ : ι ↦ (⇑Φ)^[r]) v = fun i ↦ d i • v i := by
    funext i
    rw [Pi.map_apply, hv]
  rw [← (hw.iterate_right r).eq, Pi.map_iterate, h, ιMulti_family_smul]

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
