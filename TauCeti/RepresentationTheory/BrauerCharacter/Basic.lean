/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Charpoly
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.LinearAlgebra.Eigenspace.Split
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.RepresentationTheory.LinHom.Basic
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Brauer characters

Let `k` be a field and `m` a positive integer, and fix an isomorphism
`τ : rootsOfUnity m k ≃* rootsOfUnity m L` onto the `m`-th roots of unity of a commutative ring
`L` (the case of interest is `L = ℂ`, with `k` of characteristic `p`, `p ∤ m` and `k` containing
a primitive `m`-th root of unity). The **Brauer character** `ρ.brauerCharacter p τ` of a
representation `ρ` of a group `G` on a finite-dimensional `k`-vector space takes, at a `p`-regular
`g` (an element of order prime to `p`), the value `∑ τ(λ)`, the sum over the roots `λ` of the
characteristic polynomial of `ρ g` counted with multiplicity, and the value `0` at the other
elements. A root that is not an `m`-th root of unity contributes `0`
(`TauCeti.rootsOfUnityLift`); when the order of `g` divides `m`, every root is an `m`-th root of
unity, so this convention is never used there.

When the order of `g` divides `m` and `k` contains a primitive `m`-th root of unity, `ρ g` is
diagonalizable over `k` itself (`Module.End.iSup_eigenspace_eq_top_of_pow_eq_one`): it is
annihilated by `X ^ m - 1`, which splits into distinct linear factors. In an eigenbasis the
Brauer character is the sum of the `τ`-lifts of the eigenvalues, and the tensor product formula
follows from the tensor product of eigenbases.

## Main definitions

* `TauCeti.rootsOfUnityLift τ`: the function `k → L` that is `τ` on the `m`-th roots of unity and
  `0` elsewhere.
* `Representation.brauerCharacter p τ ρ`: the Brauer character of `ρ`.

## Main results

* `TauCeti.rootsOfUnityLift_neg_one`: for an integral domain `L`, `-1` lifts to `-1` when it is an
  `m`-th root of unity other than `1`.
* `TauCeti.sum_map_rootsOfUnityLift_nthRoots_one`: if `k` contains a primitive `m`-th root of unity
  and `L` is an integral domain, the lifts of the `d`-th roots of unity of `k` sum to `1` if `d = 1`
  and to `0` otherwise, for `d ∣ m`.
* `TauCeti.sum_map_rootsOfUnityLift_roots_charpoly_eq_zero_of_conj_smul`: under the same hypotheses,
  an operator `f` on a finite-dimensional space with `f ^ m = 1` that is conjugate to `ζ • f` for an
  `m`-th root of unity `ζ ≠ 1` has lifted characteristic-root sum `0`.
* `Representation.brauerCharacter_one`: the value at `1` is the dimension;
  `Representation.brauerCharacter_trivial`: so is the value of the trivial representation at every
  `p`-regular element.
* `Representation.Equiv.brauerCharacter_eq`, `Representation.brauerCharacter_conj`: invariance
  under isomorphism and conjugation; `Representation.brauerCharacter_mem_classFunction` restates
  the latter as membership in `TauCeti.ClassFunction`.
* `Representation.brauerCharacter_eq_subrepresentation_add_quotient`: additivity on an invariant
  subspace and its quotient; `Representation.brauerCharacter_prod` on direct sums.
* `Representation.brauerCharacter_dual`: the Brauer character of the dual is `g ↦ φ(g⁻¹)`.
* `Representation.brauerCharacter_comp`: restriction and inflation along a homomorphism at
  `p`-regular elements; `Representation.brauerCharacter_comp_of_injective` at every element along
  an injective homomorphism.
* `Representation.brauerCharacter_ofLinearCharacter`: the Brauer character of a one-dimensional
  representation at a `p`-regular element is the lift of its character.
* `Representation.brauerCharacter_eq_sum_of_apply_eq_smul`,
  `Representation.exists_brauerCharacter_eq_sum`: at a `p`-regular element with an eigenbasis the
  Brauer character is the sum of the lifted eigenvalues; when `k` contains a primitive `m`-th root
  of unity, its values at the `p`-regular elements of order dividing `m` are sums of `dim V` roots
  of unity of `L`.
* `Representation.brauerCharacter_tprod`: when `k` contains a primitive `m`-th root of unity,
  the Brauer character of a tensor product is the product at every element of order dividing `m`.
* `Representation.brauerCharacter_linHom`: under the same hypotheses, the Brauer character of
  `Hom_k(ρ, σ)` is `g ↦ φ_ρ(g⁻¹) φ_σ(g)`.
* `Representation.brauerCharacter_eq_of_dvd`: compatibility with a change of `m` to a multiple and
  of `τ` to an isomorphism that agrees with it on the `m`-th roots of unity, at every element of
  order dividing `m`.
* `Representation.brauerCharacter_eq_map`: changing the target ring of `τ` along a ring
  homomorphism maps the Brauer character.
* `Representation.brauerCharacter_baseChange`: when `k` contains a primitive `m`-th root of
  unity, invariance under scalar extension to `k'` with an isomorphism `τ'` compatible with `τ`, at
  every element of order dividing `m`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, 2016, §10.1, p. 170, and
  Proposition 10.1.3, pp. 170–171.
* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Lecture 1.
-/

public section

open Module Polynomial

namespace TauCeti

variable {k L : Type*} [CommMonoid k] [CommMonoidWithZero L] {m : ℕ} [NeZero m]

open Classical in
/-- The lift of an element of `k` along `τ : rootsOfUnity m k ≃* rootsOfUnity m L`: the image
under `τ` of an `m`-th root of unity, and `0` for an element that is not an `m`-th root of
unity. -/
noncomputable def rootsOfUnityLift (τ : rootsOfUnity m k ≃* rootsOfUnity m L) (x : k) : L :=
  if h : x ^ m = 1 then ((τ (rootsOfUnity.mkOfPowEq x h) : Lˣ) : L) else 0

variable (τ : rootsOfUnity m k ≃* rootsOfUnity m L)

/-- An `m`-th root of unity lifts to its image under `τ`. -/
theorem rootsOfUnityLift_of_pow_eq_one {x : k} (h : x ^ m = 1) :
    rootsOfUnityLift τ x = ((τ (rootsOfUnity.mkOfPowEq x h) : Lˣ) : L) := by
  simp [rootsOfUnityLift, h]

/-- An element that is not an `m`-th root of unity lifts to `0`. -/
theorem rootsOfUnityLift_of_pow_ne_one {x : k} (h : x ^ m ≠ 1) : rootsOfUnityLift τ x = 0 := by
  simp [rootsOfUnityLift, h]

/-- An element of `rootsOfUnity m k` lifts to its image under `τ`. -/
@[simp]
theorem rootsOfUnityLift_coe (ζ : rootsOfUnity m k) :
    rootsOfUnityLift τ ((ζ : kˣ) : k) = ((τ ζ : Lˣ) : L) := by
  have h : ((ζ : kˣ) : k) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity m _).1 ζ.property, Units.val_one]
  rw [rootsOfUnityLift_of_pow_eq_one τ h]
  congr 3
  ext
  rw [rootsOfUnity.coe_mkOfPowEq]

/-- Lifting the image of an `m`-th root of unity recovers that root when the inverse
equivalence agrees with the monoid homomorphism on roots of unity. -/
theorem rootsOfUnityLift_map_of_pow_eq_one (f : L →* k)
    (hf : ∀ ζ : rootsOfUnity m L, ((τ.symm ζ : kˣ) : k) = f ((ζ : Lˣ) : L))
    {x : L} (hx : x ^ m = 1) : rootsOfUnityLift τ (f x) = x := by
  let ζ := rootsOfUnity.mkOfPowEq x hx
  simpa only [hf, MulEquiv.apply_symm_apply, ζ, rootsOfUnity.coe_mkOfPowEq] using
    rootsOfUnityLift_coe τ (τ.symm ζ)

/-- The lift of `1` is `1`. -/
@[simp]
theorem rootsOfUnityLift_one : rootsOfUnityLift τ (1 : k) = 1 := by
  simpa using rootsOfUnityLift_coe τ 1

/-- The lift is multiplicative on `m`-th roots of unity. -/
theorem rootsOfUnityLift_mul {x y : k} (hx : x ^ m = 1) (hy : y ^ m = 1) :
    rootsOfUnityLift τ (x * y) = rootsOfUnityLift τ x * rootsOfUnityLift τ y := by
  have hxy : (x * y) ^ m = 1 := by rw [mul_pow, hx, hy, one_mul]
  rw [rootsOfUnityLift_of_pow_eq_one τ hx, rootsOfUnityLift_of_pow_eq_one τ hy,
    rootsOfUnityLift_of_pow_eq_one τ hxy, ← Units.val_mul, ← Subgroup.coe_mul, ← map_mul]
  congr 3
  ext
  simp

/-- The lift of a power of an `m`-th root of unity is the power of its lift. -/
theorem rootsOfUnityLift_pow {x : k} (hx : x ^ m = 1) (j : ℕ) :
    rootsOfUnityLift τ (x ^ j) = rootsOfUnityLift τ x ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hxj : (x ^ j) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]
    rw [pow_succ, rootsOfUnityLift_mul τ hxj hx, ih, pow_succ]

/-- The lift is injective on multisets of `m`-th roots of unity. -/
theorem eq_of_map_rootsOfUnityLift_eq {s t : Multiset k} (hs : ∀ x ∈ s, x ^ m = 1)
    (ht : ∀ x ∈ t, x ^ m = 1) (h : s.map (rootsOfUnityLift τ) = t.map (rootsOfUnityLift τ)) :
    s = t := by
  have hinj : Set.InjOn (rootsOfUnityLift τ) {x | x ^ m = 1} := fun x hx y hy hxy ↦ by
    rw [rootsOfUnityLift_of_pow_eq_one τ hx, rootsOfUnityLift_of_pow_eq_one τ hy] at hxy
    simpa using congrArg (fun ζ : rootsOfUnity m k ↦ ((ζ : kˣ) : k))
      (τ.injective (Subtype.ext (Units.ext hxy)))
  -- Mapping back along a left inverse on the `m`-th roots of unity recovers each multiset.
  have hback (u : Multiset k) (hu : ∀ x ∈ u, x ^ m = 1) :
      (u.map (rootsOfUnityLift τ)).map (Function.invFunOn (rootsOfUnityLift τ) {x | x ^ m = 1}) =
        u := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun x hx ↦ hinj.leftInvOn_invFunOn (hu x hx)).trans
      (Multiset.map_id u)
  rw [← hback s hs, ← hback t ht, h]

end TauCeti

namespace TauCeti

variable {k L : Type*} [Field k] [CommRing L] [IsDomain L] {m : ℕ} [NeZero m]
  (τ : rootsOfUnity m k ≃* rootsOfUnity m L)

/-- **`-1` lifts to `-1`.** If `-1 ≠ 1` is an `m`-th root of unity of `k` (so `m` is even and the
characteristic is not `2`) and `L` is an integral domain, then `-1` lifts to `-1`. -/
theorem rootsOfUnityLift_neg_one (hk : (-1 : k) ≠ 1) (hm : (-1 : k) ^ m = 1) :
    rootsOfUnityLift τ (-1 : k) = -1 := by
  have hsq : rootsOfUnityLift τ (-1 : k) * rootsOfUnityLift τ (-1 : k) = 1 := by
    rw [← rootsOfUnityLift_mul τ hm hm, neg_one_mul, neg_neg, rootsOfUnityLift_one]
  refine (mul_self_eq_one_iff.1 hsq).resolve_left fun h ↦ hk ?_
  rw [rootsOfUnityLift_of_pow_eq_one τ hm] at h
  have h' : rootsOfUnity.mkOfPowEq (-1 : k) hm = 1 :=
    τ.injective (by rw [map_one]; exact Subtype.ext (Units.ext (by simpa using h)))
  simpa using congrArg (fun ζ : rootsOfUnity m k ↦ ((ζ : kˣ) : k)) h'

/-- **The lifts of the `d`-th roots of unity sum to `0` unless `d = 1`.** If `k` contains a
primitive `m`-th root of unity, `L` is an integral domain and `d ∣ m`, then the lifts along `τ` of
the `d`-th roots of unity of `k` sum to `1` if `d = 1` and to `0` otherwise. -/
theorem sum_map_rootsOfUnityLift_nthRoots_one [HasEnoughRootsOfUnity k m] {d : ℕ} (hd : d ∣ m) :
    ((nthRoots d (1 : k)).map (rootsOfUnityLift τ)).sum = if d = 1 then 1 else 0 := by
  have : NeZero d := ⟨fun h ↦ NeZero.ne m (Nat.eq_zero_of_zero_dvd (h ▸ hd))⟩
  have := HasEnoughRootsOfUnity.of_dvd k hd
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k d
  have hζm : ζ ^ m = 1 := by
    obtain ⟨c, rfl⟩ := hd
    rw [pow_mul, hζ.pow_eq_one, one_pow]
  let u : rootsOfUnity m k := rootsOfUnity.mkOfPowEq ζ hζm
  have hu : IsPrimitiveRoot u d := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff, ← IsPrimitiveRoot.coe_units_iff]
    simpa [u] using hζ
  have hη : IsPrimitiveRoot ((τ u : Lˣ) : L) d := by
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.coe_submonoidClass_iff]
    exact hu.map_of_injective τ.injective
  have hlift (i : ℕ) : rootsOfUnityLift τ (ζ ^ i * 1) = ((τ u : Lˣ) : L) ^ i := by
    have h : ζ ^ i * 1 = (((u ^ i : rootsOfUnity m k) : kˣ) : k) := by simp [u]
    rw [h, rootsOfUnityLift_coe, map_pow]
    simp
  rw [hζ.nthRoots_eq (one_pow d), Multiset.map_map, Function.comp_def]
  simp_rw [hlift]
  rw [← Finset.range_val, ← Finset.sum_eq_multiset_sum]
  split_ifs with h1
  · subst h1
    simp
  · exact hη.geom_sum_eq_zero (lt_of_le_of_ne (NeZero.one_le) (Ne.symm h1))

/-- **A finite-order operator conjugate to a nontrivial root-of-unity multiple of itself has lifted
characteristic-root sum `0`.** Let `k` contain a primitive `m`-th root of unity, let `L` be an
integral domain and let `f` act on a finite-dimensional space. If `f ^ m = 1` and some linear
equivalence `e` conjugates `f` to `ζ • f` with `ζ` an `m`-th root of unity other than `1`, then the
lifts along `τ` of the characteristic roots of `f` sum to `0`. -/
theorem sum_map_rootsOfUnityLift_roots_charpoly_eq_zero_of_conj_smul {V : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [HasEnoughRootsOfUnity k m]
    (f : Module.End k V) (hpow : f ^ m = 1) (ζ : rootsOfUnity m k) (hζ : ζ ≠ 1) (e : V ≃ₗ[k] V)
    (he : e.conj f = (((ζ : kˣ) : k) • f)) :
    (f.charpoly.roots.map (rootsOfUnityLift τ)).sum = 0 := by
  classical
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k m
  obtain ⟨b, d, hb, hd⟩ := Module.End.exists_basis_apply_eq_smul_of_pow_eq_one hz hpow
  let c : k := ((ζ : kˣ) : k)
  have hc : c ^ m = 1 := by
    dsimp only [c]
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity m _).mp ζ.property, Units.val_one]
  have hchar : (c • f).charpoly = f.charpoly := by
    rw [← he, LinearEquiv.charpoly_conj]
  have hbd (i : Fin (finrank k V)) : (c • f) (b i) = (c * d i) • b i := by
    rw [LinearMap.smul_apply, hb, smul_smul]
  have hsum' := LinearMap.sum_map_roots_charpoly_of_apply_eq_smul b hbd (rootsOfUnityLift τ)
  simp only [hchar, LinearMap.sum_map_roots_charpoly_of_apply_eq_smul b hb,
    rootsOfUnityLift_mul τ hc (hd _), ← Finset.mul_sum] at hsum'
  have hlift : rootsOfUnityLift τ c ≠ 1 := by
    dsimp only [c]
    rw [rootsOfUnityLift_coe]
    exact fun h ↦ hζ (τ.injective (Subtype.ext (Units.ext (by simpa using h))))
  -- By `hsum'`, scaling by the lift of `c` fixes the root sum, so `1 - lift c` annihilates it;
  -- since `hlift` makes that factor nonzero, the root sum vanishes.
  have hprod : (1 - rootsOfUnityLift τ c) * ∑ i, rootsOfUnityLift τ (d i) = 0 := by
    rw [sub_mul, one_mul, ← hsum', sub_self]
  rw [LinearMap.sum_map_roots_charpoly_of_apply_eq_smul b hb]
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hlift.symm)

end TauCeti

namespace Representation

open TauCeti

variable {k L G V W : Type*} [Field k] [CommRing L] {m : ℕ} [NeZero m]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

section Monoid

variable [Monoid G]

open Classical in
/-- The **Brauer character** of a representation `ρ` of `G` on a finite-dimensional `k`-vector
space, for a prime `p` and an isomorphism `τ : rootsOfUnity m k ≃* rootsOfUnity m L`: at an
element `g` of order prime to `p`, the sum of the `τ`-lifts of the roots of the characteristic
polynomial of `ρ g`, counted with multiplicity; at the other elements, `0`. -/
noncomputable def brauerCharacter (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (ρ : Representation k G V) (g : G) : L :=
  if p.Coprime (orderOf g) then ((ρ g).charpoly.roots.map (rootsOfUnityLift τ)).sum else 0

variable (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L) (ρ : Representation k G V)
  (σ : Representation k G W)

/-- The Brauer character at a `p`-regular element. -/
theorem brauerCharacter_of_coprime {g : G} (hg : p.Coprime (orderOf g)) :
    ρ.brauerCharacter p τ g = ((ρ g).charpoly.roots.map (rootsOfUnityLift τ)).sum := by
  simp [brauerCharacter, hg]

/-- The Brauer character vanishes at an element whose order is not prime to `p`. -/
theorem brauerCharacter_of_not_coprime {g : G} (hg : ¬ p.Coprime (orderOf g)) :
    ρ.brauerCharacter p τ g = 0 := by
  simp [brauerCharacter, hg]

/-- The Brauer character at `1` is the dimension. -/
@[simp]
theorem brauerCharacter_one : ρ.brauerCharacter p τ 1 = finrank k V := by
  rw [brauerCharacter_of_coprime p τ ρ (by simp), map_one, LinearMap.charpoly_one, ← C_1,
    roots_pow, roots_X_sub_C]
  simp [Multiset.map_nsmul, Multiset.sum_nsmul]

/-- An element acting as the identity has Brauer character the dimension at a `p`-regular
element. -/
theorem brauerCharacter_of_apply_eq_one {g : G} (hg : p.Coprime (orderOf g)) (h : ρ g = 1) :
    ρ.brauerCharacter p τ g = finrank k V := by
  rw [brauerCharacter_of_coprime p τ ρ hg, h, ← map_one ρ,
    ← brauerCharacter_of_coprime p τ ρ (by simp), brauerCharacter_one]

/-- The trivial representation has Brauer character the dimension at every `p`-regular
element. -/
theorem brauerCharacter_trivial {g : G} (hg : p.Coprime (orderOf g)) :
    (trivial k G V).brauerCharacter p τ g = finrank k V :=
  brauerCharacter_of_apply_eq_one p τ _ hg (LinearMap.ext fun _ ↦ by simp)

variable {ρ σ} in
/-- Isomorphic representations have the same Brauer character. -/
theorem Equiv.brauerCharacter_eq (φ : ρ.Equiv σ) :
    ρ.brauerCharacter p τ = σ.brauerCharacter p τ := by
  ext g
  simp only [brauerCharacter, φ.charpoly_apply_eq]

/-- **Additivity.** The Brauer character of `ρ` is the sum of those of an invariant subspace and of
the quotient by it. -/
theorem brauerCharacter_eq_subrepresentation_add_quotient (U : Submodule k V)
    (le_comap : ∀ g, U ≤ U.comap (ρ g)) (g : G) :
    ρ.brauerCharacter p τ g = (ρ.subrepresentation U le_comap).brauerCharacter p τ g +
      (ρ.quotient U le_comap).brauerCharacter p τ g := by
  by_cases hg : p.Coprime (orderOf g)
  · simp only [brauerCharacter_of_coprime p τ _ hg]
    rw [ρ.charpoly_apply_eq_subrepresentation_mul_quotient U le_comap g,
      roots_mul ((LinearMap.charpoly_monic _).mul (LinearMap.charpoly_monic _)).ne_zero,
      Multiset.map_add, Multiset.sum_add]
  · simp [brauerCharacter_of_not_coprime p τ _ hg]

/-- The Brauer character of a direct sum is the sum of the Brauer characters. -/
@[simp]
theorem brauerCharacter_prod (g : G) :
    (ρ.prod σ).brauerCharacter p τ g = ρ.brauerCharacter p τ g + σ.brauerCharacter p τ g := by
  by_cases hg : p.Coprime (orderOf g)
  · simp only [brauerCharacter_of_coprime p τ _ hg]
    rw [charpoly_prod_apply,
      roots_mul ((LinearMap.charpoly_monic _).mul (LinearMap.charpoly_monic _)).ne_zero,
      Multiset.map_add, Multiset.sum_add]
  · simp [brauerCharacter_of_not_coprime p τ _ hg]

/-- **Restriction and inflation.** Along a homomorphism `f : H →* G`, the Brauer character of
`ρ ∘ f` at a `p`-regular element `h` is that of `ρ` at `f h`. -/
theorem brauerCharacter_comp {H : Type*} [Monoid H] (f : H →* G) {h : H}
    (hh : p.Coprime (orderOf h)) :
    brauerCharacter p τ (ρ.comp f) h = ρ.brauerCharacter p τ (f h) := by
  rw [brauerCharacter_of_coprime p τ _ hh,
    brauerCharacter_of_coprime p τ _ (hh.coprime_dvd_right (orderOf_map_dvd f h)),
    MonoidHom.coe_comp, Function.comp_apply]

/-- Along an injective homomorphism `f : H →* G`, for instance the inclusion of a subgroup, the
Brauer character of `ρ ∘ f` is the restriction of that of `ρ`. -/
theorem brauerCharacter_comp_of_injective {H : Type*} [Monoid H] (f : H →* G)
    (hf : Function.Injective f) (h : H) :
    brauerCharacter p τ (ρ.comp f) h = ρ.brauerCharacter p τ (f h) := by
  by_cases hh : p.Coprime (orderOf h)
  · exact brauerCharacter_comp p τ ρ f hh
  · rw [brauerCharacter_of_not_coprime p τ _ hh, brauerCharacter_of_not_coprime p τ _
      (by rwa [orderOf_injective f hf])]

/-- In a basis `b` of eigenvectors of `ρ g`, with `ρ g (b i) = d i • b i`, the Brauer character at
a `p`-regular `g` is the sum of the lifts of the eigenvalues `d i`. -/
theorem brauerCharacter_eq_sum_of_apply_eq_smul {ι : Type*} [Fintype ι] {g : G}
    (hg : p.Coprime (orderOf g)) (b : Basis ι k V) {d : ι → k}
    (hb : ∀ i, ρ g (b i) = d i • b i) :
    ρ.brauerCharacter p τ g = ∑ i, rootsOfUnityLift τ (d i) := by
  rw [brauerCharacter_of_coprime p τ ρ hg, LinearMap.sum_map_roots_charpoly_of_apply_eq_smul b hb]

variable {ρ} in
/-- If the order of `g` divides `m` and `k` contains a primitive `m`-th root of unity, then `ρ g`
is diagonal in some basis, with eigenvalues `m`-th roots of unity. -/
theorem exists_basis_apply_eq_smul [HasEnoughRootsOfUnity k m] {g : G} (hgm : orderOf g ∣ m) :
    ∃ (b : Basis (Fin (finrank k V)) k V) (d : Fin (finrank k V) → k),
      (∀ i, ρ g (b i) = d i • b i) ∧ ∀ i, d i ^ m = 1 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k m
  exact Module.End.exists_basis_apply_eq_smul_of_pow_eq_one hζ
    (orderOf_dvd_iff_pow_eq_one.1 ((orderOf_map_dvd ρ g).trans hgm))

/-- The Brauer character of the one-dimensional representation of a character `χ : G →* kˣ`
at a `p`-regular `g` is the lift of `χ g`. -/
theorem brauerCharacter_ofLinearCharacter (χ : G →* kˣ) {g : G} (hg : p.Coprime (orderOf g)) :
    (ofLinearCharacter χ).brauerCharacter p τ g = rootsOfUnityLift τ (χ g : k) := by
  rw [brauerCharacter_eq_sum_of_apply_eq_smul p τ _ hg (Basis.singleton Unit k) (d := fun _ ↦ χ g)
    fun _ ↦ by simp, Finset.univ_unique, Finset.sum_singleton]

/-- **Values are sums of roots of unity.** If the order of `g` divides `m` and `k` contains a
primitive `m`-th root of unity, the Brauer character at a `p`-regular `g` is a sum of `dim V`
roots of unity of `L`. -/
theorem exists_brauerCharacter_eq_sum [HasEnoughRootsOfUnity k m] {g : G}
    (hg : p.Coprime (orderOf g)) (hgm : orderOf g ∣ m) :
    ∃ ζ : Fin (finrank k V) → rootsOfUnity m L,
      ρ.brauerCharacter p τ g = ∑ i, ((ζ i : Lˣ) : L) := by
  obtain ⟨b, d, hb, hd⟩ := exists_basis_apply_eq_smul (ρ := ρ) hgm
  refine ⟨fun i ↦ τ (rootsOfUnity.mkOfPowEq (d i) (hd i)), ?_⟩
  rw [brauerCharacter_eq_sum_of_apply_eq_smul p τ ρ hg b hb]
  exact Finset.sum_congr rfl fun i _ ↦ rootsOfUnityLift_of_pow_eq_one τ (hd i)

/-- **Compatibility with a change of `m` and `τ`.** Let `τ'` be an isomorphism for some `m'`, for
instance a multiple of `m`, that agrees with `τ` on the `m`-th roots of unity. At every element
whose order divides `m`, the Brauer characters for `τ` and for `τ'` agree. -/
theorem brauerCharacter_eq_of_dvd {m' : ℕ} [NeZero m']
    (τ' : rootsOfUnity m' k ≃* rootsOfUnity m' L)
    (hτ : ∀ x : k, x ^ m = 1 → rootsOfUnityLift τ' x = rootsOfUnityLift τ x) {g : G}
    (hgm : orderOf g ∣ m) : ρ.brauerCharacter p τ' g = ρ.brauerCharacter p τ g := by
  by_cases hg : p.Coprime (orderOf g)
  · rw [brauerCharacter_of_coprime p τ' ρ hg, brauerCharacter_of_coprime p τ ρ hg]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun x hx ↦
      hτ x (Module.End.pow_eq_one_of_isRoot_charpoly
        (orderOf_dvd_iff_pow_eq_one.1 ((orderOf_map_dvd ρ g).trans hgm)) (isRoot_of_mem_roots hx)))
  · rw [brauerCharacter_of_not_coprime p τ' ρ hg, brauerCharacter_of_not_coprime p τ ρ hg]

/-- **Change of the target ring.** Let `f : L →+* L'` be a ring homomorphism and `τ'` an
isomorphism into the `m`-th roots of unity of `L'` that is `τ` followed by `f`. Then the Brauer
character for `τ'` is `f` of the Brauer character for `τ`. -/
theorem brauerCharacter_eq_map {L' : Type*} [CommRing L'] (f : L →+* L')
    (τ' : rootsOfUnity m k ≃* rootsOfUnity m L')
    (hτ : ∀ ζ : rootsOfUnity m k, ((τ' ζ : L'ˣ) : L') = f ((τ ζ : Lˣ) : L)) (g : G) :
    ρ.brauerCharacter p τ' g = f (ρ.brauerCharacter p τ g) := by
  by_cases hg : p.Coprime (orderOf g)
  · rw [brauerCharacter_of_coprime p τ' ρ hg, brauerCharacter_of_coprime p τ ρ hg,
      map_multiset_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ ↦ ?_)
    by_cases hx : x ^ m = 1
    · rw [Function.comp_apply, rootsOfUnityLift_of_pow_eq_one τ' hx,
        rootsOfUnityLift_of_pow_eq_one τ hx, hτ]
    · rw [Function.comp_apply, rootsOfUnityLift_of_pow_ne_one τ' hx,
        rootsOfUnityLift_of_pow_ne_one τ hx, map_zero]
  · rw [brauerCharacter_of_not_coprime p τ' ρ hg, brauerCharacter_of_not_coprime p τ ρ hg,
      map_zero]

/-- **Invariance under scalar extension.** Let `k'` be a field extension of `k` and `τ'` an
isomorphism for `k'` that agrees with `τ` on the `m`-th roots of unity of `k`. If `k` contains a
primitive `m`-th root of unity, then at every element whose order divides `m`, the Brauer
character of the scalar extension `k' ⊗[k] V` for `τ'` is that of `V` for `τ`. -/
theorem brauerCharacter_baseChange [HasEnoughRootsOfUnity k m] (k' : Type*) [Field k']
    [Algebra k k'] (τ' : rootsOfUnity m k' ≃* rootsOfUnity m L)
    (hτ : ∀ x : k, x ^ m = 1 → rootsOfUnityLift τ' (algebraMap k k' x) = rootsOfUnityLift τ x)
    {g : G} (hgm : orderOf g ∣ m) :
    (ρ.baseChange k').brauerCharacter p τ' g = ρ.brauerCharacter p τ g := by
  by_cases hg : p.Coprime (orderOf g)
  · obtain ⟨b, d, hb, hd⟩ := exists_basis_apply_eq_smul (ρ := ρ) hgm
    rw [brauerCharacter_of_coprime p τ' _ hg, baseChange_apply, LinearMap.charpoly_baseChange,
      LinearMap.charpoly_eq_prod_of_apply_eq_smul b hb, Polynomial.map_prod,
      brauerCharacter_eq_sum_of_apply_eq_smul p τ ρ hg b hb]
    simp only [Polynomial.map_sub, map_X, map_C]
    rw [roots_prod_X_sub_C_map, Multiset.map_map]
    exact Finset.sum_congr rfl fun i _ ↦ hτ _ (hd i)
  · rw [brauerCharacter_of_not_coprime p τ' _ hg, brauerCharacter_of_not_coprime p τ ρ hg]

/-- **Scalar extension without roots of unity.** Let `k'` be a field extension of `k` and `σ'` a
representation over `k'` whose characteristic polynomial at `g` is that of `ρ g` mapped to `k'`.
Then the Brauer character of `k' ⊗[k] V` at `g` is that of `σ'`, for every `τ'`; `k` need not
contain any root of unity. -/
theorem brauerCharacter_baseChange_eq_of_charpoly (k' : Type*) [Field k'] [Algebra k k']
    {W' : Type*} [AddCommGroup W'] [Module k' W'] [FiniteDimensional k' W']
    (σ' : Representation k' G W') (τ' : rootsOfUnity m k' ≃* rootsOfUnity m L) {g : G}
    (h : (σ' g).charpoly = (ρ g).charpoly.map (algebraMap k k')) :
    (ρ.baseChange k').brauerCharacter p τ' g = σ'.brauerCharacter p τ' g := by
  simp only [brauerCharacter, baseChange_apply, LinearMap.charpoly_baseChange, h]

/-- **Tensor products.** If `k` contains a primitive `m`-th root of unity, then at every element
whose order divides `m`, the Brauer character of `ρ ⊗ σ` is the product of those of `ρ` and
`σ`. -/
theorem brauerCharacter_tprod [HasEnoughRootsOfUnity k m] {g : G} (hgm : orderOf g ∣ m) :
    (ρ.tprod σ).brauerCharacter p τ g = ρ.brauerCharacter p τ g * σ.brauerCharacter p τ g := by
  by_cases hg : p.Coprime (orderOf g)
  · obtain ⟨b, d, hb, hd⟩ := exists_basis_apply_eq_smul (ρ := ρ) hgm
    obtain ⟨c, e, hc, he⟩ := exists_basis_apply_eq_smul (ρ := σ) hgm
    rw [brauerCharacter_eq_sum_of_apply_eq_smul p τ ρ hg b hb,
      brauerCharacter_eq_sum_of_apply_eq_smul p τ σ hg c hc,
      brauerCharacter_eq_sum_of_apply_eq_smul p τ (ρ.tprod σ) hg (b.tensorProduct c)
        (d := fun x ↦ d x.1 * e x.2) (fun x ↦ by
          rw [tprod_apply, Basis.tensorProduct_apply', TensorProduct.map_tmul, hb, hc,
            TensorProduct.smul_tmul_smul]),
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      rootsOfUnityLift_mul τ (hd i) (he j)
  · simp [brauerCharacter_of_not_coprime p τ _ hg]

end Monoid

section Group

variable [Group G] (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L) (ρ : Representation k G V)

/-- The Brauer character is constant on conjugacy classes. -/
@[simp]
theorem brauerCharacter_conj (g h : G) :
    ρ.brauerCharacter p τ (g * h * g⁻¹) = ρ.brauerCharacter p τ h := by
  have ho : orderOf (g * h * g⁻¹) = orderOf h := ((SemiconjBy.conj_mk g h).orderOf_eq g).symm
  simp only [brauerCharacter, ho, charpoly_apply_conj]

/-- The Brauer character is a class function. -/
theorem brauerCharacter_mem_classFunction : ρ.brauerCharacter p τ ∈ ClassFunction L G :=
  ClassFunction.mem_iff.mpr fun g h ↦ ρ.brauerCharacter_conj p τ h g

/-- **Duals.** The Brauer character of the contragredient representation is `g ↦ φ(g⁻¹)`. -/
@[simp]
theorem brauerCharacter_dual (g : G) :
    ρ.dual.brauerCharacter p τ g = ρ.brauerCharacter p τ g⁻¹ := by
  simp only [brauerCharacter, orderOf_inv, charpoly_dual_apply]

/-- **Brauer characters of spaces of linear maps.** If `k` contains a primitive `m`-th root of
unity, then at every element whose order divides `m`, the Brauer character of `Hom_k(ρ, σ)` is
`g ↦ φ_ρ(g⁻¹) φ_σ(g)`. -/
theorem brauerCharacter_linHom [HasEnoughRootsOfUnity k m] (σ : Representation k G W) {g : G}
    (hgm : orderOf g ∣ m) :
    (linHom ρ σ).brauerCharacter p τ g =
      ρ.brauerCharacter p τ g⁻¹ * σ.brauerCharacter p τ g := by
  rw [← brauerCharacter_dual, ← brauerCharacter_tprod p τ _ _ hgm]
  exact congrFun (Equiv.brauerCharacter_eq p τ (Equiv.dualTensorHomOfProjective ρ σ)).symm g

end Group

end Representation
