/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Pulling coefficients of a monoid algebra back along a map

For an injective map `f : M → N`, Mathlib's `MonoidAlgebra.comapDomain f hf : R[N] → R[M]` keeps
the coefficients of an element of `R[N]` at the points of the range of `f` and drops the others.
This file adds its interaction with the module structure and with `MonoidAlgebra.mapDomain`, and,
for an injective group homomorphism `φ : K →* G`, its interaction with multiplication.

Along `φ`, `comapDomain φ` is the *restriction to the subgroup* `Set.range φ`: it is a retraction of
`mapDomain φ`, and it is linear for the two-sided action of `R[K]` on `R[G]` through `mapDomain φ`.
Together with the monomials at a transversal of `Set.range φ` it decomposes every element of `R[G]`:
for a family `t` of representatives of the right cosets `Set.range φ * t i`,
`y = ∑ i, mapDomain φ (comapDomain φ (y * single (t i)⁻¹ 1)) * single (t i) 1`, and symmetrically
for the left cosets. These identities are what show that `R[G]` is free over `R[K]` on the coset
representatives with explicit coordinates, and they are the levelwise input for the same
statement about completed group algebras.

When `M` is finite, coefficients can be pulled back along an arbitrary map `f : M → N`, injective
or not: `comapDomainOfFinite R f : R[N] → R[M]` sends `x` to `m ↦ x(f m)`. It sends `single n r`
to `∑_{f m = n} single m r`, and for an equivariant `f` it intertwines the permutation
representations `Representation.ofMulAction`.

## Main results

* `MonoidAlgebra.comapDomain_smul`: `comapDomain` commutes with scalar multiplication.
* `MonoidAlgebra.comapDomainLinearMap`: along an injective monoid homomorphism, `comapDomain` as
  an `R`-linear map, with its coefficients, `MonoidAlgebra.comapDomainLinearMap_id`,
  `MonoidAlgebra.comapDomainLinearMap_comp`, `MonoidAlgebra.comapDomainLinearMap_one` and
  `MonoidAlgebra.comapDomainLinearMap_mapDomain`, and its commutation with a change of
  coefficients, `MonoidAlgebra.comapDomainLinearMap_mapRingHom`.
* `MonoidAlgebra.comapDomainLinearMap_comp_mapDomainBialgHom`: over a commutative semiring, it is a
  linear left inverse of the homomorphism of bialgebras `MonoidAlgebra.mapDomainBialgHom R f`.
* `MonoidAlgebra.comapDomain_mapDomain`: `comapDomain f` is a retraction of `mapDomain f`.
* `MonoidAlgebra.comapDomainOfFinite`: for finite `M`, pulling coefficients back along any map
  `f : M → N`, as an `R`-linear map, with its coefficients and its equivariance
  `MonoidAlgebra.comapDomainOfFinite_ofMulAction`.
* `MonoidAlgebra.mapDomain_comapDomain_eq_comapDomain_mapDomain`: `comapDomain` commutes with
  `mapDomain` along a commutative square in which every point mapped into the range of one
  injection already lies in the range of the other.
* `MonoidAlgebra.comapDomain_mapDomain_mul`, `MonoidAlgebra.comapDomain_mul_mapDomain`: along an
  injective group homomorphism `φ`, `comapDomain φ` is linear for the left and right actions of
  the source group algebra through `mapDomain φ`. The left version only needs a monoid as target,
  and has the additive form `AddMonoidAlgebra.comapDomain_mapDomain_mul`.
* `MonoidAlgebra.sum_mapDomain_comapDomain_mul_single`,
  `MonoidAlgebra.sum_single_mul_mapDomain_comapDomain`: the decomposition of an element of `R[G]`
  along representatives of the right, respectively left, cosets of `Set.range φ`.
-/

public section

namespace MonoidAlgebra

variable {R : Type*} [Semiring R]

section Map

variable {M N : Type*}

/-- `comapDomain` commutes with scalar multiplication. -/
@[simp]
theorem comapDomain_smul {S : Type*} [SMulZeroClass S R] (f : M → N) (hf : f.Injective) (s : S)
    (x : MonoidAlgebra R N) : comapDomain f hf (s • x) = s • comapDomain f hf x :=
  ext <| by simp [Finsupp.comapDomain_smul_of_injective hf]

/-- Pulling back along an injective map the coefficients pushed forward along it recovers the
original element. -/
@[simp]
theorem comapDomain_mapDomain (f : M → N) (hf : f.Injective) (x : MonoidAlgebra R M) :
    comapDomain f hf (mapDomain f x) = x :=
  ext <| by rw [coeff_comapDomain, coeff_mapDomain, Finsupp.comapDomain_mapDomain _ hf]

/-- A monomial pulled back and pushed forward along an injective map survives exactly when its
index lies in the range of the map. -/
theorem mapDomain_comapDomain_single (f : M → N) (hf : f.Injective) (n : N) (r : R)
    [Decidable (n ∈ Set.range f)] :
    mapDomain f (comapDomain f hf (single n r)) = if n ∈ Set.range f then single n r else 0 := by
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    rw [comapDomain_single_map, mapDomain_single]
  · rw [comapDomain_single_of_notMem_range hn, mapDomain_zero]

/-- `comapDomain` commutes with `mapDomain` along a commutative square `b ∘ f₁ = f₂ ∘ a` of maps
with `f₁`, `f₂` injective, provided that every point which `b` maps into the range of `f₂` lies in
the range of `f₁`. -/
theorem mapDomain_comapDomain_eq_comapDomain_mapDomain {M₂ N₂ : Type*} {f₁ : M → N}
    (hf₁ : f₁.Injective) {f₂ : M₂ → N₂} (hf₂ : f₂.Injective) {a : M → M₂} {b : N → N₂}
    (hcomm : ∀ m, b (f₁ m) = f₂ (a m)) (hrange : ∀ n, b n ∈ Set.range f₂ → n ∈ Set.range f₁)
    (x : MonoidAlgebra R N) :
    mapDomain a (comapDomain f₁ hf₁ x) = comapDomain f₂ hf₂ (mapDomain b x) := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [comapDomain_add, mapDomain_add, hx, hy, mapDomain_add, comapDomain_add]
  | single n r =>
    by_cases hn : n ∈ Set.range f₁
    · obtain ⟨m, rfl⟩ := hn
      rw [comapDomain_single_map, mapDomain_single, mapDomain_single, hcomm,
        comapDomain_single_map]
    · rw [comapDomain_single_of_notMem_range hn, mapDomain_zero, mapDomain_single,
        comapDomain_single_of_notMem_range (mt (hrange n) hn)]

end Map

section Finite

variable {M N : Type*} [Finite M]

variable (R) in
/-- **Pulling coefficients back along a map out of a finite type.** For a map `f : M → N` with `M`
finite, the `R`-linear map `R[N] → R[M]` sending `x` to `m ↦ x(f m)`
(`MonoidAlgebra.coeff_comapDomainOfFinite`). Unlike `MonoidAlgebra.comapDomain`, `f` need not be
injective: the monomial `single n r` goes to `∑_{f m = n} single m r`. -/
noncomputable def comapDomainOfFinite (f : M → N) : MonoidAlgebra R N →ₗ[R] MonoidAlgebra R M :=
  (coeffFunLinearEquiv R).symm.toLinearMap ∘ₗ
    LinearMap.funLeft R R f ∘ₗ Finsupp.lcoeFun ∘ₗ (coeffLinearEquiv R).toLinearMap

/-- The coefficient of `comapDomainOfFinite R f x` at `m` is the coefficient of `x` at `f m`. -/
@[simp]
theorem coeff_comapDomainOfFinite (f : M → N) (x : MonoidAlgebra R N) (m : M) :
    (comapDomainOfFinite R f x).coeff m = x.coeff (f m) := by
  simp [comapDomainOfFinite, LinearMap.funLeft_apply]

/-- Pulling coefficients back along a map `f` that commutes with the actions of a group `G`
intertwines the permutation representations of `G` on `R[N]` and `R[M]`. -/
theorem comapDomainOfFinite_ofMulAction {G : Type*} [Group G] [MulAction G M] [MulAction G N]
    (f : M → N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) (g : G) (x : MonoidAlgebra R N) :
    comapDomainOfFinite R f (Representation.ofMulAction R G N g x) =
      Representation.ofMulAction R G M g (comapDomainOfFinite R f x) := by
  ext m
  simp only [coeff_comapDomainOfFinite, Representation.coeff_ofMulAction, hf]

end Finite

section LinearMap

variable {G H : Type*} [Monoid G] [Monoid H]

/-- The **restriction of coefficients** `R[G] → R[H]` along an injective homomorphism
`f : H →* G`, as an `R`-linear map: the coefficient of `comapDomainLinearMap f hf x` at `h` is
that of `x` at `f h`. For a subgroup `H ≤ G` it sends `z` to `z_H`, which keeps the coefficients
on `H`. -/
noncomputable def comapDomainLinearMap (f : H →* G) (hf : Function.Injective f) :
    MonoidAlgebra R G →ₗ[R] MonoidAlgebra R H where
  toFun := comapDomain f hf
  map_add' := comapDomain_add _ _
  map_smul' := comapDomain_smul f hf

/-- The coefficient of `comapDomainLinearMap f hf x` at `h` is the coefficient of `x` at `f h`. -/
@[simp]
theorem coeff_comapDomainLinearMap (f : H →* G) (hf : Function.Injective f) (x : MonoidAlgebra R G)
    (h : H) : (comapDomainLinearMap f hf x).coeff h = x.coeff (f h) := by
  simp [comapDomainLinearMap]

/-- Restriction of coefficients along `f` is a left inverse of `mapDomain f`. -/
@[simp]
theorem comapDomainLinearMap_mapDomain (f : H →* G) (hf : Function.Injective f)
    (x : MonoidAlgebra R H) : comapDomainLinearMap f hf (mapDomain f x) = x :=
  comapDomain_mapDomain f hf x

/-- Restriction of coefficients along the identity is the identity. -/
@[simp]
theorem comapDomainLinearMap_id (x : MonoidAlgebra R G) :
    comapDomainLinearMap (MonoidHom.id G) Function.injective_id x = x := by
  ext
  simp

/-- Restriction of coefficients along a composite is the composite of the restrictions. -/
theorem comapDomainLinearMap_comp {K : Type*} [Monoid K] (f₂ : H →* G) (hf₂ : Function.Injective f₂)
    (f₁ : K →* H) (hf₁ : Function.Injective f₁) (x : MonoidAlgebra R G) :
    comapDomainLinearMap (f₂.comp f₁) (hf₂.comp hf₁) x =
      comapDomainLinearMap f₁ hf₁ (comapDomainLinearMap f₂ hf₂ x) := by
  ext
  simp

/-- The restriction of `1` is `1`. -/
@[simp]
theorem comapDomainLinearMap_one (f : H →* G) (hf : Function.Injective f) :
    comapDomainLinearMap f hf (1 : MonoidAlgebra R G) = 1 := by
  ext h
  simpa [one_def] using Finsupp.single_apply_left hf (1 : H) h (1 : R)

/-- Restriction of coefficients commutes with applying a ring homomorphism to the coefficients. -/
@[simp]
theorem comapDomainLinearMap_mapRingHom {S : Type*} [Semiring S] (f : R →+* S) (ι : H →* G)
    (hι : Function.Injective ι) (x : MonoidAlgebra R G) :
    comapDomainLinearMap ι hι (mapRingHom G f x) =
      mapRingHom H f (comapDomainLinearMap ι hι x) := by
  ext h
  simp

/-- Restriction of coefficients along `f` is a linear left inverse of the homomorphism of bialgebras
`mapDomainBialgHom R f`. -/
theorem comapDomainLinearMap_comp_mapDomainBialgHom {R : Type*} [CommSemiring R] (f : H →* G)
    (hf : Function.Injective f) :
    comapDomainLinearMap f hf ∘ₗ (mapDomainBialgHom R f : R[H] →ₐ[R] R[G]).toLinearMap = .id := by
  refine LinearMap.ext fun x ↦ ?_
  have h : mapDomainBialgHom R f x = mapDomain f x :=
    ext <| by rw [coeff_mapDomainBialgHom_apply, coeff_mapDomain]
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, BialgHom.coe_toAlgHom, h,
    comapDomainLinearMap_mapDomain, LinearMap.id_apply]

end LinearMap

section Group

variable {K G : Type*} [Group K]

/-- Along an injective monoid homomorphism `φ : K →* G` out of a group, pulling coefficients back
is linear for the left action of `R[K]` on `R[G]` through `mapDomain φ`. -/
@[to_additive (dont_translate := R)
/-- Along an injective additive monoid homomorphism `φ : K →+ G` out of an additive group, pulling
coefficients back is linear for the left action of `R[K]` on `R[G]` through `mapDomain φ`. -/]
theorem comapDomain_mapDomain_mul [Monoid G] (φ : K →* G) (hφ : Function.Injective φ)
    (a : MonoidAlgebra R K) (y : MonoidAlgebra R G) :
    comapDomain φ hφ (mapDomain φ a * y) = a * comapDomain φ hφ y := by
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, add_mul, comapDomain_add, ha, hb, add_mul]
  | single k r =>
    induction y using induction_linear with
    | zero => simp
    | add y z hy hz => rw [mul_add, comapDomain_add, hy, hz, comapDomain_add, mul_add]
    | single g s =>
      rw [mapDomain_single, single_mul_single]
      by_cases hg : g ∈ Set.range φ
      · obtain ⟨k', rfl⟩ := hg
        rw [← map_mul, comapDomain_single_map, comapDomain_single_map, single_mul_single]
      · have hkg : φ k * g ∉ Set.range φ := fun ⟨k', hk'⟩ ↦
          hg ⟨k⁻¹ * k', by rw [map_mul, hk', ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
            one_mul]⟩
        rw [comapDomain_single_of_notMem_range hkg, comapDomain_single_of_notMem_range hg,
          mul_zero]

variable [Group G] (φ : K →* G) (hφ : Function.Injective φ)

/-- Along an injective group homomorphism `φ : K →* G`, pulling coefficients back is linear for
the right action of `R[K]` on `R[G]` through `mapDomain φ`. -/
theorem comapDomain_mul_mapDomain (y : MonoidAlgebra R G) (a : MonoidAlgebra R K) :
    comapDomain φ hφ (y * mapDomain φ a) = comapDomain φ hφ y * a := by
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, mul_add, comapDomain_add, ha, hb, mul_add]
  | single k r =>
    induction y using induction_linear with
    | zero => simp
    | add y z hy hz => rw [add_mul, comapDomain_add, hy, hz, comapDomain_add, add_mul]
    | single g s =>
      rw [mapDomain_single, single_mul_single]
      by_cases hg : g ∈ Set.range φ
      · obtain ⟨k', rfl⟩ := hg
        rw [← map_mul, comapDomain_single_map, comapDomain_single_map, single_mul_single]
      · have hgk : g * φ k ∉ Set.range φ := fun ⟨k', hk'⟩ ↦
          hg ⟨k' * k⁻¹, by rw [map_mul, hk', map_inv, mul_inv_cancel_right]⟩
        rw [comapDomain_single_of_notMem_range hgk, comapDomain_single_of_notMem_range hg,
          zero_mul]

/-- **Decomposition along right cosets.** If `t` is a family of representatives of the right
cosets of `φ.range` (every `g` lies in `φ.range * t i` for exactly one `i`), every element `y` of
`R[G]` is the sum over `i` of the part of `y * (t i)⁻¹` supported on `φ.range`, multiplied on the
right by `t i`. -/
theorem sum_mapDomain_comapDomain_mul_single {ι : Type*} [Fintype ι] (t : ι → G)
    (ht : ∀ g, ∃! i, g * (t i)⁻¹ ∈ Set.range φ) (y : MonoidAlgebra R G) :
    ∑ i, mapDomain φ (comapDomain φ hφ (y * single (t i)⁻¹ 1)) * single (t i) 1 = y := by
  classical
  induction y using induction_linear with
  | zero => simp
  | add y z hy hz =>
    simp only [add_mul, comapDomain_add, mapDomain_add, Finset.sum_add_distrib, hy, hz]
  | single g r =>
    obtain ⟨i, hi, hi'⟩ := ht g
    rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)]
    · rw [single_mul_single, mul_one, mapDomain_comapDomain_single, ite_eq_left hi,
        single_mul_single, inv_mul_cancel_right, mul_one]
    · rw [single_mul_single, mul_one, mapDomain_comapDomain_single,
        ite_eq_right fun h ↦ hj (hi' j h), zero_mul]

/-- **Decomposition along left cosets.** If `s` is a family of representatives of the left
cosets of `φ.range` (every `g` lies in `s i * φ.range` for exactly one `i`), every element `y` of
`R[G]` is the sum over `i` of `s i` multiplied on the right by the part of `(s i)⁻¹ * y` supported
on `φ.range`. -/
theorem sum_single_mul_mapDomain_comapDomain {ι : Type*} [Fintype ι] (s : ι → G)
    (hs : ∀ g, ∃! i, (s i)⁻¹ * g ∈ Set.range φ) (y : MonoidAlgebra R G) :
    ∑ i, single (s i) 1 * mapDomain φ (comapDomain φ hφ (single (s i)⁻¹ 1 * y)) = y := by
  classical
  induction y using induction_linear with
  | zero => simp
  | add y z hy hz =>
    simp only [mul_add, comapDomain_add, mapDomain_add, Finset.sum_add_distrib, hy, hz]
  | single g r =>
    obtain ⟨i, hi, hi'⟩ := hs g
    rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)]
    · rw [single_mul_single, one_mul, mapDomain_comapDomain_single, ite_eq_left hi,
        single_mul_single, mul_inv_cancel_left, one_mul]
    · rw [single_mul_single, one_mul, mapDomain_comapDomain_single,
        ite_eq_right fun h ↦ hj (hi' j h), mul_zero]

end Group

end MonoidAlgebra
