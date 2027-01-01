/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.Basic
public import TauCeti.Order.Compare
public import TauCeti.RepresentationTheory.HeckeAlgebra.ParabolicDescent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Congruence
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring

/-!
# Descent of spherical functions on `GL_m` to standard Levi subgroups

Let `R → K` be a homomorphism of commutative rings, and let `b` be a ranking of the
finite index type `m`. Let `M` and `N` be the groups of block diagonal and of block upper
unitriangular matrices in `GL_m(K)`: the Levi subgroup and the unipotent radical of the standard
parabolic subgroup of `b`. For a character `δ` of `M` that is trivial on `M ∩ GL_m(R)`, the descent
to `M` of a Hecke function `f` of level `GL_m(R)` is

`g ↦ δ g * ∑ f (g * u)`, the sum over `u ∈ N ⧸ N(R)`,

a Hecke function of level `M ∩ GL_m(R)` on `M`. If `b'` is a ranking with a finer partition of the
indices than `b`, and `M'` is its Levi subgroup, there is a descent from `M` to `M'` in the same
way, with a weight `δ'`. If `b'` is finer than `b` as a ranking, and if `δ` is trivial on the block
upper unitriangular matrices for `b'` in `M`, then the composite is the descent from `GL_m(K)` to
`M'` with the weight `δ|_{M'} δ'`.

Take a linear order of `m` for which `b` is monotone, and let `b'` be the identity of `m`. Then `M'`
is the diagonal torus. For a unit `π` of `K`, the value at `π ^ a` of the descent of `f` to the
torus is the constant term of `f` at `a`, multiplied by the value of the weight at `π ^ a`. So the
two-step descent through `M` has there the constant term of `f` multiplied by both weights. If the
weights are trivial, `R` is a discrete valuation ring with fraction field `K` and `π` is a
uniformizer, these values are the coefficients of the unnormalized Satake transform of `f`.

If `R` is a valuation ring with fraction field `K`, descent from `GL_m(K)` and between Levi
subgroups is a homomorphism of algebras, by the Iwasawa decomposition.

The normalized descent, for `δ = δ_P^{1/2}`, is in
`TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.LeviDescent.Normalized`.

## Main definitions

* `HeckeRing.GLn.leviDescent`: descent from `GL_m(K)` to a standard Levi subgroup.
* `HeckeRing.GLn.leviDescentLevi`: descent between standard Levi subgroups.
* `HeckeRing.GLn.leviDescentAlgHom`, `HeckeRing.GLn.leviDescentLeviAlgHom`: the same maps as
  homomorphisms of algebras, for a valuation ring.

## Main results

* `HeckeRing.GLn.leviDescent_one`, `HeckeRing.GLn.leviDescentLevi_one`: descent preserves the unit.
* `HeckeRing.GLn.leviDescentLevi_leviDescent_apply`,
  `HeckeRing.GLn.leviDescentLevi_leviDescentLevi_apply`: descent in stages, from `GL_m(K)` and from
  a standard Levi subgroup, with the product of the weights.
* `HeckeRing.GLn.leviDescent_id_diagGL`: the values of the descent to the diagonal torus are
  constant terms, multiplied by the weight.
* `HeckeRing.GLn.leviDescentLevi_leviDescent_diagGL`: the values of the descent to the diagonal
  torus through `M` are constant terms, multiplied by both weights, if the weight for `M` is trivial
  on the upper unitriangular matrices in `M`.
* `HeckeRing.GLn.leviDescent_const_apply`, `HeckeRing.GLn.leviDescentLevi_self_apply`: descent from
  `GL_m(K)` or from `M` to itself only multiplies by the weight.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* P. Cartier, *Representations of `p`-adic groups: a survey*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), Part 1, §4.2.
-/

public section

open Matrix TauCeti Subgroup.HeckeFunctionAlgebra
open scoped Pointwise

namespace HeckeRing.GLn

variable {R K m α β A : Type*} [CommRing R] [CommRing K] [Algebra R K] [Fintype m]
  [LinearOrder α] [LinearOrder β] [CommSemiring A]

section DecidableEq

variable [DecidableEq m] {b : m → α} {b' : m → β}

/-- **Descent of spherical functions to a standard Levi subgroup.** Let `M` and `N` be the groups of
block diagonal and of block upper unitriangular matrices in `GL_m(K)` for the ranking `b`. The
descent of a Hecke function `f` of level `GL_m(R)` is the Hecke function
`g ↦ δ g * ∑ f (g * u)` of level `M ∩ GL_m(R)` on `M`, with `u` in `N ⧸ N(R)`. The weight `δ` is a
character of `M` that is trivial on `M ∩ GL_m(R)`. -/
noncomputable def leviDescent (b : m → α) (δ : leviSubgroup b K →* A)
    (hδ : ∀ g : leviSubgroup b K, (g : GL m K) ∈ integralGL R K m → δ g = 1) :
    (integralGL R K m).HeckeFunctionAlgebra A →ₗ[A]
      ((integralGL R K m).subgroupOf (leviSubgroup b K)).HeckeFunctionAlgebra A :=
  -- The level `(GL_m(R)).comap M.subtype` of the general construction is `GL_m(R).subgroupOf M` by
  -- definition of `Subgroup.subgroupOf`, and `M.subtype g` is `(g : GL m K)` by definition.
  parabolicDescent (φ := (leviSubgroup b K).subtype) (N := unitriangularSubgroup b K)
    (fun g ↦ leviSubgroup_le_normalizer_unitriangularSubgroup K b g.property)
    (fun g _ hu ↦ mem_range_generalLinearGroupMap_of_mul_mem_of_mem_leviSubgroup g.property hu) δ hδ

/-- The defining sum of the descent of a spherical function. -/
theorem leviDescent_apply {δ : leviSubgroup b K →* A}
    (hδ : ∀ g : leviSubgroup b K, (g : GL m K) ∈ integralGL R K m → δ g = 1)
    (f : (integralGL R K m).HeckeFunctionAlgebra A) (g : leviSubgroup b K) :
    leviDescent b δ hδ f g = δ g * ∑ᶠ u : unitriangularSubgroup b K ⧸
      (integralGL R K m).subgroupOf (unitriangularSubgroup b K), f (g * (u.out : GL m K)) :=
  parabolicDescent_apply _ _ _ _ _ _

/-- Descent to a standard Levi subgroup sends the unit of the algebra of Hecke functions to the
unit. -/
@[simp]
theorem leviDescent_one {δ : leviSubgroup b K →* A}
    (hδ : ∀ g : leviSubgroup b K, (g : GL m K) ∈ integralGL R K m → δ g = 1) :
    leviDescent b δ hδ (1 : (integralGL R K m).HeckeFunctionAlgebra A) = 1 :=
  parabolicDescent_one _ _ _ _

/-- For a constant ranking the Levi subgroup is `GL_m(K)`, and descent is multiplication by the
weight. -/
@[simp]
theorem leviDescent_const_apply (c : α) {δ : leviSubgroup (fun _ : m ↦ c) K →* A}
    (hδ : ∀ g : leviSubgroup (fun _ : m ↦ c) K, (g : GL m K) ∈ integralGL R K m → δ g = 1)
    (f : (integralGL R K m).HeckeFunctionAlgebra A) (g : leviSubgroup (fun _ : m ↦ c) K) :
    leviDescent (fun _ ↦ c) δ hδ f g = δ g * f g := by
  rw [leviDescent_apply, unitriangularSubgroup_const, Subgroup.finsum_apply_mul_out_bot]

end DecidableEq

section Levi

variable {α : Type*} [DecidableEq m] {b : m → α} {b' : m → β}

/-- **Descent between standard Levi subgroups.** Let `b'` be a ranking of the indices whose
partition is finer than that of a labelling `b`, with Levi subgroups `M' ≤ M`, and let `N'` be the
group of block upper unitriangular matrices for `b'`. The descent of a Hecke function `f` of level
`M ∩ GL_m(R)` on `M` is the Hecke function `g ↦ δ g * ∑ f (g * u)` of level `M' ∩ GL_m(R)` on `M'`,
with `u` in `(N' ∩ M) ⧸ (N' ∩ M)(R)`. The labels of `b` need not be ordered. -/
noncomputable def leviDescentLevi (h : ∀ i j, b' i = b' j → b i = b j)
    (δ : leviSubgroup b' K →* A)
    (hδ : ∀ g : leviSubgroup b' K, (g : GL m K) ∈ integralGL R K m → δ g = 1) :
    ((integralGL R K m).subgroupOf (leviSubgroup b K)).HeckeFunctionAlgebra A →ₗ[A]
      ((integralGL R K m).subgroupOf (leviSubgroup b' K)).HeckeFunctionAlgebra A :=
  -- The level `(GL_m(R) ∩ M).comap (inclusion : M' → M)` of the general construction is
  -- `GL_m(R) ∩ M'` by `Subgroup.comap_inclusion_subgroupOf`, which holds by definition. In the same
  -- way the condition on products in `M` is by definition the one in `GL_m`.
  parabolicDescent (φ := Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq h))
    (N := (unitriangularSubgroup b' K).subgroupOf (leviSubgroup b K))
    (fun g ↦ blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer K b b'
      (leviSubgroup_le_blockTriangularGroup g.property))
    (fun g _ hu ↦ mem_range_generalLinearGroupMap_of_mul_mem_of_mem_leviSubgroup g.property hu) δ hδ

/-- The defining sum of the descent between standard Levi subgroups. -/
theorem leviDescentLevi_apply (h : ∀ i j, b' i = b' j → b i = b j) {δ : leviSubgroup b' K →* A}
    (hδ : ∀ g : leviSubgroup b' K, (g : GL m K) ∈ integralGL R K m → δ g = 1)
    (f : ((integralGL R K m).subgroupOf (leviSubgroup b K)).HeckeFunctionAlgebra A)
    (g : leviSubgroup b' K) :
    leviDescentLevi h δ hδ f g =
      δ g * ∑ᶠ u : (unitriangularSubgroup b' K).subgroupOf (leviSubgroup b K) ⧸
          ((integralGL R K m).subgroupOf (leviSubgroup b K)).subgroupOf
            ((unitriangularSubgroup b' K).subgroupOf (leviSubgroup b K)),
        f (Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq h) g *
          (u.out : leviSubgroup b K)) :=
  parabolicDescent_apply _ _ _ _ _ _

/-- Descent between standard Levi subgroups sends the unit of the algebra of Hecke functions to the
unit. -/
@[simp]
theorem leviDescentLevi_one (h : ∀ i j, b' i = b' j → b i = b j) {δ : leviSubgroup b' K →* A}
    (hδ : ∀ g : leviSubgroup b' K, (g : GL m K) ∈ integralGL R K m → δ g = 1) :
    leviDescentLevi h δ hδ
      (1 : ((integralGL R K m).subgroupOf (leviSubgroup b K)).HeckeFunctionAlgebra A) = 1 :=
  parabolicDescent_one _ _ _ _

/-- Descent from a standard Levi subgroup to itself is multiplication by the weight. -/
@[simp]
theorem leviDescentLevi_self_apply {b : m → β} {δ : leviSubgroup b K →* A}
    (hδ : ∀ g : leviSubgroup b K, (g : GL m K) ∈ integralGL R K m → δ g = 1)
    (f : ((integralGL R K m).subgroupOf (leviSubgroup b K)).HeckeFunctionAlgebra A)
    (g : leviSubgroup b K) : leviDescentLevi (fun _ _ ↦ id) δ hδ f g = δ g * f g := by
  rw [leviDescentLevi_apply, unitriangularSubgroup_subgroupOf_leviSubgroup_self,
    Subgroup.finsum_apply_mul_out_bot]
  exact congrArg (δ g * f ·) (Subtype.ext (Subgroup.coe_inclusion _ _))

/-- **Descent between standard Levi subgroups in stages.** Let `b'` be a ranking whose partition is
finer than that of a labelling `b`, and let `b''` be a ranking finer than `b'`, with Levi subgroups
`M'' ≤ M' ≤ M`. If the weight `δ` is trivial on the block upper unitriangular matrices for `b''` in
`M'`, then descent from `M` to `M'` followed by descent from `M'` to `M''` is descent from `M` to
`M''` with the product of the weights. -/
theorem leviDescentLevi_leviDescentLevi_apply {γ : Type*} [LinearOrder γ] {b'' : m → γ}
    (h : ∀ i j, b' i = b' j → b i = b j) (h' : ∀ i j, b' i < b' j → b'' i < b'' j)
    {δ : leviSubgroup b' K →* A}
    (hδ : ∀ g : leviSubgroup b' K, (g : GL m K) ∈ integralGL R K m → δ g = 1)
    (hδN : ∀ g : leviSubgroup b' K, (g : GL m K) ∈ unitriangularSubgroup b'' K → δ g = 1)
    {δ' : leviSubgroup b'' K →* A}
    (hδ' : ∀ g : leviSubgroup b'' K, (g : GL m K) ∈ integralGL R K m → δ' g = 1)
    {δ'' : leviSubgroup b'' K →* A} (hδδ : ∀ g, δ'' g =
      δ (Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq (eq_imp_eq_of_lt_imp_lt h')) g) * δ' g)
    (f : ((integralGL R K m).subgroupOf (leviSubgroup b K)).HeckeFunctionAlgebra A)
    (g : leviSubgroup b'' K) :
    leviDescentLevi (eq_imp_eq_of_lt_imp_lt h') δ' hδ' (leviDescentLevi h δ hδ f) g =
      leviDescentLevi (fun i j hij ↦ h i j (eq_imp_eq_of_lt_imp_lt h' i j hij)) δ''
        (fun g hg ↦ by simp [hδδ, hδ (Subgroup.inclusion _ g) hg, hδ' g hg]) f g :=
  -- As in `leviDescentLevi_leviDescent_apply`, the composite of the inclusions `M'' → M' → M` is
  -- the inclusion of `M''` by definition, and so are the levels.
  parabolicDescent_parabolicDescent_apply
    (φ := Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq h)) _ _ _ hδ _ _ hδ'
    (unitriangularSubgroup_subgroupOf_leviSubgroup_eq_sup h h') hδN hδδ f g

end Levi

section Stages

variable [DecidableEq m] {b : m → α} {b' : m → β}

/-- **Descent of spherical functions in stages.** Let `b'` be a ranking finer than `b`, with Levi
subgroups `M' ≤ M`. If the weight `δ` is trivial on the block upper unitriangular matrices for `b'`
in `M`, then descent from `GL_m(K)` to `M` followed by descent from `M` to `M'` is descent from
`GL_m(K)` to `M'` with the product of the weights. -/
theorem leviDescentLevi_leviDescent_apply (h : ∀ i j, b i < b j → b' i < b' j)
    {δ : leviSubgroup b K →* A}
    (hδ : ∀ g : leviSubgroup b K, (g : GL m K) ∈ integralGL R K m → δ g = 1)
    (hδN : ∀ g : leviSubgroup b K, (g : GL m K) ∈ unitriangularSubgroup b' K → δ g = 1)
    {δ' : leviSubgroup b' K →* A}
    (hδ' : ∀ g : leviSubgroup b' K, (g : GL m K) ∈ integralGL R K m → δ' g = 1)
    {δ'' : leviSubgroup b' K →* A} (hδδ : ∀ g, δ'' g =
      δ (Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq (eq_imp_eq_of_lt_imp_lt h)) g) * δ' g)
    (f : (integralGL R K m).HeckeFunctionAlgebra A) (g : leviSubgroup b' K) :
    leviDescentLevi (eq_imp_eq_of_lt_imp_lt h) δ' hδ' (leviDescent b δ hδ f) g =
      leviDescent b' δ''
        (fun g hg ↦ by simp [hδδ, hδ (Subgroup.inclusion _ g) hg, hδ' g hg]) f g :=
  -- The general theorem gives descent along the composite of the inclusions `M' → M → GL_m(K)`. It
  -- is the inclusion of `M'` by `Subgroup.subtype_comp_inclusion`. This and the identification of
  -- the levels, `Subgroup.comap_inclusion_subgroupOf`, hold by definition.
  parabolicDescent_parabolicDescent_apply (φ := (leviSubgroup b K).subtype) _ _ _ hδ _ _ hδ'
    (by rw [Subgroup.subgroupOf_map_subtype, Subgroup.sup_eq_closure_mul,
      ← coe_unitriangularSubgroup_eq_mul h, Subgroup.closure_eq])
    hδN hδδ f g

end Stages

section Torus

variable [LinearOrder m]

/-- **The descent to the diagonal torus is the constant term.** The value at `π ^ a` of the descent
of `f` to the diagonal torus is the constant term of `f` at `a`, multiplied by the weight. -/
theorem leviDescent_id_diagGL {δ : leviSubgroup (id : m → m) K →* A}
    (hδ : ∀ g : leviSubgroup (id : m → m) K, (g : GL m K) ∈ integralGL R K m → δ g = 1)
    (f : (integralGL R K m).HeckeFunctionAlgebra A) (π : Kˣ) (a : m → ℤ) :
    leviDescent id δ hδ f ⟨_, diagGL_mem_leviSubgroup id fun i ↦ π ^ a i⟩ =
      δ ⟨_, diagGL_mem_leviSubgroup id fun i ↦ π ^ a i⟩ * constantTerm π f a := by
  rw [leviDescent_apply, constantTerm_apply,
    unitriangularSubgroup_eq_upperUnitriangularGroup_of_strictMono strictMono_id]

/-- **Constant terms are compatible with descent in stages.** Let `b` be a monotone ranking, with
Levi subgroup `M`, and let `f` be a spherical function on `GL_m(K)`. Descend `f` to `M` with a
weight `δ` that is trivial on the upper unitriangular matrices in `M`, and then from `M` to the
diagonal torus with a weight `δ'`. The value at `π ^ a` is the constant term of `f` at `a`,
multiplied by the values of both weights. -/
theorem leviDescentLevi_leviDescent_diagGL {b : m → α} (hb : Monotone b)
    {δ : leviSubgroup b K →* A}
    (hδ : ∀ g : leviSubgroup b K, (g : GL m K) ∈ integralGL R K m → δ g = 1)
    (hδN : ∀ g : leviSubgroup b K, (g : GL m K) ∈ upperUnitriangularGroup m K → δ g = 1)
    {δ' : leviSubgroup (id : m → m) K →* A}
    (hδ' : ∀ g : leviSubgroup (id : m → m) K, (g : GL m K) ∈ integralGL R K m → δ' g = 1)
    (f : (integralGL R K m).HeckeFunctionAlgebra A) (π : Kˣ) (a : m → ℤ) :
    leviDescentLevi (b' := id) (fun _ _ ↦ congrArg b) δ' hδ' (leviDescent b δ hδ f)
        ⟨_, diagGL_mem_leviSubgroup id fun i ↦ π ^ a i⟩ =
      δ ⟨_, diagGL_mem_leviSubgroup b fun i ↦ π ^ a i⟩ *
        δ' ⟨_, diagGL_mem_leviSubgroup id fun i ↦ π ^ a i⟩ * constantTerm π f a := by
  let ι := Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq (R := K) (τ := b) (τ' := id)
    fun _ _ ↦ congrArg b)
  rw [leviDescentLevi_leviDescent_apply (b := b) (b' := id) (fun _ _ ↦ hb.reflect_lt) hδ
    (fun g hg ↦ hδN g
      ((unitriangularSubgroup_eq_upperUnitriangularGroup_of_strictMono strictMono_id).le hg))
    hδ' (δ'' := δ.comp ι * δ') (fun _ ↦ rfl), leviDescent_id_diagGL]
  have hι : ι ⟨_, diagGL_mem_leviSubgroup id fun i ↦ π ^ a i⟩ =
      ⟨_, diagGL_mem_leviSubgroup b fun i ↦ π ^ a i⟩ := Subtype.ext (Subgroup.coe_inclusion _ _)
  rw [_root_.mul_apply, MonoidHom.comp_apply, hι]

end Torus

section ValuationRing

variable {F : Type*} [Field F] [IsDomain R] [ValuationRing R] [Algebra R F] [IsFractionRing R F]
  [DecidableEq m]

/-- **Descent to a standard Levi subgroup is a homomorphism of algebras**, for a valuation ring `R`
with fraction field `F`. -/
noncomputable def leviDescentAlgHom (b : m → α) (δ : leviSubgroup b F →* A)
    (hδ : ∀ g : leviSubgroup b F, (g : GL m F) ∈ integralGL R F m → δ g = 1) :
    (integralGL R F m).HeckeFunctionAlgebra A →ₐ[A]
      ((integralGL R F m).subgroupOf (leviSubgroup b F)).HeckeFunctionAlgebra A :=
  -- As in `leviDescent`, `Subgroup.subgroupOf` identifies the levels.
  parabolicDescentAlgHom (φ := (leviSubgroup b F).subtype)
    (fun g ↦ leviSubgroup_le_normalizer_unitriangularSubgroup F b g.property)
    (fun g _ hu ↦ mem_range_generalLinearGroupMap_of_mul_mem_of_mem_leviSubgroup g.property hu) δ hδ
    (by rw [Subgroup.coe_subtype, Subtype.range_coe,
      leviSubgroup_mul_unitriangularSubgroup_mul_integralGL_eq_univ])

/-- The algebra homomorphism `leviDescentAlgHom` is `leviDescent`. The low priority lets the `simp`
lemmas for homomorphisms of algebras, such as `map_mul`, apply first. -/
@[simp low]
theorem leviDescentAlgHom_apply {b : m → α} {δ : leviSubgroup b F →* A}
    (hδ : ∀ g : leviSubgroup b F, (g : GL m F) ∈ integralGL R F m → δ g = 1)
    (f : (integralGL R F m).HeckeFunctionAlgebra A) :
    leviDescentAlgHom b δ hδ f = leviDescent b δ hδ f :=
  parabolicDescentAlgHom_apply _ _ _ _ _ _

/-- **Descent between standard Levi subgroups is a homomorphism of algebras**, for a valuation ring
`R` with fraction field `F`. -/
noncomputable def leviDescentLeviAlgHom {α : Type*} {b : m → α} {b' : m → β}
    (h : ∀ i j, b' i = b' j → b i = b j) (δ : leviSubgroup b' F →* A)
    (hδ : ∀ g : leviSubgroup b' F, (g : GL m F) ∈ integralGL R F m → δ g = 1) :
    ((integralGL R F m).subgroupOf (leviSubgroup b F)).HeckeFunctionAlgebra A →ₐ[A]
      ((integralGL R F m).subgroupOf (leviSubgroup b' F)).HeckeFunctionAlgebra A :=
  -- As in `leviDescentLevi`, `Subgroup.comap_inclusion_subgroupOf` identifies the levels.
  parabolicDescentAlgHom (φ := Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq h))
    (N := (unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F))
    (fun g ↦ blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b'
      (leviSubgroup_le_blockTriangularGroup g.property))
    (fun g _ hu ↦ mem_range_generalLinearGroupMap_of_mul_mem_of_mem_leviSubgroup g.property hu) δ hδ
    (range_inclusion_mul_unitriangularSubgroup_mul_integralGL_eq_univ h)

/-- The algebra homomorphism `leviDescentLeviAlgHom` is `leviDescentLevi`. The low priority lets the
`simp` lemmas for homomorphisms of algebras, such as `map_mul`, apply first. -/
@[simp low]
theorem leviDescentLeviAlgHom_apply {α : Type*} {b : m → α} {b' : m → β}
    (h : ∀ i j, b' i = b' j → b i = b j) {δ : leviSubgroup b' F →* A}
    (hδ : ∀ g : leviSubgroup b' F, (g : GL m F) ∈ integralGL R F m → δ g = 1)
    (f : ((integralGL R F m).subgroupOf (leviSubgroup b F)).HeckeFunctionAlgebra A) :
    leviDescentLeviAlgHom h δ hδ f = leviDescentLevi h δ hδ f :=
  parabolicDescentAlgHom_apply _ _ _ _ _ _

end ValuationRing

end HeckeRing.GLn
