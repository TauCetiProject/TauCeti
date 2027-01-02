/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.LeviDescent.Basic
public import TauCeti.NumberTheory.LocalField.Haar.LeviModulus

/-!
# Normalized descent of spherical functions on `GL_m` to standard Levi subgroups

Let `F` be a nonarchimedean local field with residue field of order `q`, let `P = M N` be the
standard parabolic subgroup of `GL_m(F)` for a ranking `b` of the indices, and let `A` be a
commutative semiring with a chosen unit `s`. If `s² = q`, then `s` defines a square root
`δ_P^{1/2}` of the modulus character of `P` with values in `A`. The normalized descent of a Hecke
function `f` of level `GL_m(𝒪)` is the Hecke function

`g ↦ δ_P(g)^{1/2} * ∑ f (g * u)`, the sum over `u ∈ N ⧸ N(𝒪)`,

of level `M ∩ GL_m(𝒪)` on `M`. The sum is the integral of `u ↦ f (g u)` over `N`, for the Haar
measure for which `N(𝒪)` has volume `1`. The definition makes sense for every unit `s`, and the
results do not use the equation `s² = q`.

Normalized descent, from `GL_m(F)` and between Levi subgroups, is a homomorphism of algebras, and it
is transitive, because
`δ_Q^{1/2} = δ_P^{1/2} δ_{Q ∩ M}^{1/2}` for a parabolic subgroup `Q ≤ P`. The value at `ϖ ^ a` of
the descent to the diagonal torus is the normalized constant term
`s ^ (-∑_{i < j} (a_i - a_j)) * ∑ f (ϖ ^ a * u)`, the coefficient at `a` of the normalized Satake
transform of `f`. So the normalized Satake transform of `f`, as a function on `ℤ ^ m`, is that of
its descent to `M`.

## Main definitions

* `HeckeRing.GLn.normalizedLeviDescent`: normalized descent from `GL_m(F)` to a standard Levi
  subgroup, as a homomorphism of algebras.
* `HeckeRing.GLn.normalizedLeviDescentLevi`: normalized descent between standard Levi subgroups, as
  a homomorphism of algebras.

## Main results

* `HeckeRing.GLn.normalizedLeviDescent_const_apply`, `HeckeRing.GLn.normalizedLeviDescentLevi_self`:
  normalized descent from `GL_m(F)` or from `M` to itself does not change the function.
* `HeckeRing.GLn.normalizedLeviDescentLevi_normalizedLeviDescent`,
  `HeckeRing.GLn.normalizedLeviDescentLevi_normalizedLeviDescentLevi`: descent in stages, from
  `GL_m(F)` and from a standard Levi subgroup.
* `HeckeRing.GLn.normalizedLeviDescent_id_diagGL`: the values of the descent to the diagonal torus
  are normalized constant terms.
* `HeckeRing.GLn.normalizedLeviDescentLevi_normalizedLeviDescent_diagGL`: the normalized constant
  terms of `f` are those of its descent to `M`.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* P. Cartier, *Representations of `p`-adic groups: a survey*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), Part 1, §4.2.
-/

public section

open Matrix TauCeti ValuativeRel

namespace HeckeRing.GLn

variable {m α β A : Type*} [Fintype m] [LinearOrder α] [LinearOrder β] {F : Type*} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

variable [CommSemiring A]

section Descent

variable [DecidableEq m] {b : m → α} {b' : m → β}

/-- The weight `δ_P^{1/2}` of the normalized descent from `GL_m(F)`, on the Levi subgroup, for the
unit `s`. -/
private noncomputable def halfModulus (b : m → α) (s : Aˣ) : leviSubgroup b F →* A :=
  (Units.coeHom A).comp ((blockModulusChar F b s).comp
    (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup))

private theorem halfModulus_apply (s : Aˣ) (g : leviSubgroup b F) : halfModulus b s g =
    blockModulusChar F b s (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup g) :=
  rfl

private theorem halfModulus_eq_one (s : Aˣ) (g : leviSubgroup b F)
    (hg : (g : GL m F) ∈ integralGL 𝒪[F] F m) : halfModulus b s g = 1 := by
  rw [halfModulus_apply, Units.blockModulusChar_eq_one_of_mem_range_map s
    (by rwa [Subgroup.coe_inclusion]), Units.val_one]

/-- The weight is trivial on block upper unitriangular matrices for any ranking. -/
private theorem halfModulus_eq_one_of_mem_unitriangularSubgroup (s : Aˣ) (g : leviSubgroup b F)
    (hg : (g : GL m F) ∈ unitriangularSubgroup b' F) : halfModulus b s g = 1 := by
  rw [halfModulus_apply, Units.blockModulusChar_eq_one_of_mem_unitriangularSubgroup (b' := b') s
    (by rwa [Subgroup.coe_inclusion]), Units.val_one]

/-- The weight `δ_{Q ∩ M}^{1/2}` of the normalized descent from the Levi subgroup `M` of `b`, on the
Levi subgroup of a finer ranking `b'` with parabolic subgroup `Q`, for the unit `s`. -/
private noncomputable def halfModulusLevi (h : ∀ i j, b i < b j → b' i < b' j) (s : Aˣ) :
    leviSubgroup b' F →* A :=
  (Units.coeHom A).comp ((((unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F)).modulusChar
    (blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b')
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (exists_conjModulus_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_zpow h) s).comp
      (leviSubgroupLeviInclusion F h : leviSubgroup b' F →* _))

private theorem halfModulusLevi_apply (h : ∀ i j, b i < b j → b' i < b' j) (s : Aˣ)
    (g : leviSubgroup b' F) : halfModulusLevi h s g =
      ((unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F)).modulusChar
        (blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b')
        (one_lt_natCard_residueField (K := F) (R := ℕ))
        (exists_conjModulus_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_zpow h) s
        (leviSubgroupLeviInclusion F h g) :=
  rfl

private theorem halfModulus_eq_mul (h : ∀ i j, b i < b j → b' i < b' j) (s : Aˣ)
    (g : leviSubgroup b' F) : (halfModulus b' s g : A) = halfModulus b s
      (Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq (eq_imp_eq_of_lt_imp_lt h)) g) *
        halfModulusLevi h s g := by
  rw [halfModulus_apply, halfModulus_apply, halfModulusLevi_apply,
    blockModulusChar_eq_mul_modulusChar h, Units.val_mul]

private theorem halfModulusLevi_eq_one (h : ∀ i j, b i < b j → b' i < b' j) (s : Aˣ)
    (g : leviSubgroup b' F) (hg : (g : GL m F) ∈ integralGL 𝒪[F] F m) :
    (halfModulusLevi h s g : A) = 1 := by
  rw [halfModulusLevi_apply,
    modulusChar_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_one_of_mem_range_map h s hg,
    Units.val_one]

/-- **Normalized descent of spherical functions on `GL_m(F)` to a standard Levi subgroup**, as a
homomorphism of algebras: a Hecke function `f` of level `GL_m(𝒪)` is sent to the Hecke function
`g ↦ δ_P(g)^{1/2} * ∑ f (g * u)` of level `M ∩ GL_m(𝒪)` on the Levi subgroup `M`, with `u` in
`N ⧸ N(𝒪)`. The weight, written `δ_P^{1/2}` here, is the character `blockModulusChar F b s` of `P`
associated to the unit `s`. It is a square root of the modulus character if `s² = q`. -/
noncomputable def normalizedLeviDescent (b : m → α) (s : Aˣ) :
    (integralGL 𝒪[F] F m).HeckeFunctionAlgebra A →ₐ[A]
      ((integralGL 𝒪[F] F m).subgroupOf (leviSubgroup b F)).HeckeFunctionAlgebra A :=
  leviDescentAlgHom b (halfModulus b s) (halfModulus_eq_one s)

/-- The defining sum of the normalized descent. -/
theorem normalizedLeviDescent_apply (s : Aˣ) (f : (integralGL 𝒪[F] F m).HeckeFunctionAlgebra A)
    (g : leviSubgroup b F) :
    normalizedLeviDescent b s f g =
      blockModulusChar F b s (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup g) *
        ∑ᶠ u : unitriangularSubgroup b F ⧸
          (integralGL 𝒪[F] F m).subgroupOf (unitriangularSubgroup b F),
        f (g * (u.out : GL m F)) := by
  rw [normalizedLeviDescent, leviDescentAlgHom_apply, leviDescent_apply, halfModulus_apply]

/-- For a constant ranking the Levi subgroup is `GL_m(F)`, and normalized descent does not change
the function: the weight is trivial. -/
@[simp]
theorem normalizedLeviDescent_const_apply (c : α) (s : Aˣ)
    (f : (integralGL 𝒪[F] F m).HeckeFunctionAlgebra A) (g : leviSubgroup (fun _ : m ↦ c) F) :
    normalizedLeviDescent (fun _ ↦ c) s f g = f g := by
  rw [normalizedLeviDescent, leviDescentAlgHom_apply, leviDescent_const_apply, halfModulus_apply,
    Units.blockModulusChar_const, _root_.one_apply, Units.val_one, one_mul]

/-- **Normalized descent between standard Levi subgroups**, as a homomorphism of algebras. Let `b'`
be a ranking finer than `b`, with Levi subgroups `M' ≤ M`. This is the descent from `M` to `M'`
whose weight is the character associated to the unit `s` and the parabolic subgroup of `M` defined
by `b'`: it is `s ^ k` at elements that scale Haar measure on the unipotent radical by `q ^ k`. If
`s² = q`, it is a square root of the modulus character of that parabolic subgroup. -/
noncomputable def normalizedLeviDescentLevi (h : ∀ i j, b i < b j → b' i < b' j) (s : Aˣ) :
    ((integralGL 𝒪[F] F m).subgroupOf (leviSubgroup b F)).HeckeFunctionAlgebra A →ₐ[A]
      ((integralGL 𝒪[F] F m).subgroupOf (leviSubgroup b' F)).HeckeFunctionAlgebra A :=
  leviDescentLeviAlgHom (eq_imp_eq_of_lt_imp_lt h) (halfModulusLevi h s)
    (halfModulusLevi_eq_one h s)

/-- The defining sum of the normalized descent between standard Levi subgroups. -/
theorem normalizedLeviDescentLevi_apply (h : ∀ i j, b i < b j → b' i < b' j) (s : Aˣ)
    (f : ((integralGL 𝒪[F] F m).subgroupOf (leviSubgroup b F)).HeckeFunctionAlgebra A)
    (g : leviSubgroup b' F) :
    normalizedLeviDescentLevi h s f g =
      ((unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F)).modulusChar
        (blockTriangularGroup_subgroupOf_leviSubgroup_le_normalizer F b b')
        (one_lt_natCard_residueField (K := F) (R := ℕ))
        (exists_conjModulus_unitriangularSubgroup_subgroupOf_leviSubgroup_eq_zpow h) s
        (leviSubgroupLeviInclusion F h g) *
      ∑ᶠ u : (unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F) ⧸
          ((integralGL 𝒪[F] F m).subgroupOf (leviSubgroup b F)).subgroupOf
            ((unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F)),
        f (Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq (eq_imp_eq_of_lt_imp_lt h)) g *
          (u.out : leviSubgroup b F)) := by
  rw [normalizedLeviDescentLevi, leviDescentLeviAlgHom_apply, leviDescentLevi_apply,
    halfModulusLevi_apply]

/-- **Normalized descent in stages.** For a ranking `b'` finer than `b`, with Levi subgroups
`M' ≤ M`, normalized descent from `GL_m(F)` to `M` followed by normalized descent from `M` to `M'`
is normalized descent from `GL_m(F)` to `M'`. -/
@[simp]
theorem normalizedLeviDescentLevi_normalizedLeviDescent (h : ∀ i j, b i < b j → b' i < b' j)
    (s : Aˣ) (f : (integralGL 𝒪[F] F m).HeckeFunctionAlgebra A) :
    normalizedLeviDescentLevi h s (normalizedLeviDescent b s f) = normalizedLeviDescent b' s f := by
  ext g
  rw [normalizedLeviDescentLevi, normalizedLeviDescent, normalizedLeviDescent,
    leviDescentLeviAlgHom_apply, leviDescentAlgHom_apply, leviDescentAlgHom_apply]
  exact leviDescentLevi_leviDescent_apply h _ (halfModulus_eq_one_of_mem_unitriangularSubgroup s) _
    (halfModulus_eq_mul h s) f g

/-- Normalized descent from a standard Levi subgroup to itself is the identity. -/
@[simp]
theorem normalizedLeviDescentLevi_self (s : Aˣ)
    (f : ((integralGL 𝒪[F] F m).subgroupOf (leviSubgroup b F)).HeckeFunctionAlgebra A) :
    normalizedLeviDescentLevi (fun _ _ ↦ id) s f = f := by
  ext g
  have hs : (halfModulusLevi (b := b) (fun _ _ ↦ id) s g : A) = 1 := by
    have key := halfModulus_eq_mul (A := A) (b := b) (fun _ _ ↦ id) s g
    rw [show Subgroup.inclusion _ g = g from Subtype.ext (Subgroup.coe_inclusion _ _),
      halfModulus_apply] at key
    exact (Units.mul_right_inj _).1 (key.symm.trans (mul_one _).symm)
  rw [normalizedLeviDescentLevi, leviDescentLeviAlgHom_apply, leviDescentLevi_self_apply, hs,
    one_mul]

/-- **Normalized descent between standard Levi subgroups in stages.** For rankings `b''` finer than
`b'` and `b'` finer than `b`, with Levi subgroups `M'' ≤ M' ≤ M`, normalized descent from `M` to
`M'` followed by normalized descent from `M'` to `M''` is normalized descent from `M` to `M''`. -/
@[simp]
theorem normalizedLeviDescentLevi_normalizedLeviDescentLevi {γ : Type*} [LinearOrder γ]
    {b'' : m → γ} (h : ∀ i j, b i < b j → b' i < b' j) (h' : ∀ i j, b' i < b' j → b'' i < b'' j)
    (s : Aˣ) (f : ((integralGL 𝒪[F] F m).subgroupOf (leviSubgroup b F)).HeckeFunctionAlgebra A) :
    normalizedLeviDescentLevi h' s (normalizedLeviDescentLevi h s f) =
      normalizedLeviDescentLevi (fun i j hij ↦ h' i j (h i j hij)) s f := by
  ext g
  simp only [normalizedLeviDescentLevi, leviDescentLeviAlgHom_apply]
  refine leviDescentLevi_leviDescentLevi_apply _ h' _ (fun g hg ↦ ?_) _ (fun g ↦ ?_) f g
  · have key := halfModulus_eq_mul (A := A) h s g
    rw [halfModulus_eq_one_of_mem_unitriangularSubgroup s g hg,
      halfModulus_eq_one_of_mem_unitriangularSubgroup (b := b) (b' := b'') s _
        (by rwa [Subgroup.coe_inclusion]), one_mul] at key
    exact key.symm
  · -- Multiply by the weight for `b`, which is a unit: both sides are the weight for `b''`.
    have key := halfModulus_eq_mul (A := A) (fun i j hij ↦ h' i j (h i j hij)) s g
    have hι : Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq (eq_imp_eq_of_lt_imp_lt h))
        (Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq (eq_imp_eq_of_lt_imp_lt h')) g) =
          Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq
            (eq_imp_eq_of_lt_imp_lt fun i j hij ↦ h' i j (h i j hij))) g :=
      Subtype.ext (by simp only [Subgroup.coe_inclusion])
    rw [halfModulus_eq_mul h' s g, halfModulus_eq_mul h s, hι, mul_assoc, halfModulus_apply] at key
    exact ((Units.mul_right_inj _).1 key).symm

end Descent

section Torus

variable [LinearOrder m]

/-- **Normalized descent to the diagonal torus is the normalized constant term.** For a uniformizer
`ϖ`, the value at `ϖ ^ a` is `s ^ (-∑_{i < j} (a_i - a_j))` times the constant term at `a`. -/
theorem normalizedLeviDescent_id_diagGL (s : Aˣ) {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) (f : (integralGL 𝒪[F] F m).HeckeFunctionAlgebra A)
    (a : m → ℤ) :
    normalizedLeviDescent id s f ⟨_, diagGL_mem_leviSubgroup id fun i ↦ ϖ ^ a i⟩ =
      ((s ^ (-∑ p : m × m with p.1 < p.2, (a p.1 - a p.2)) : Aˣ) : A) * constantTerm ϖ f a := by
  rw [normalizedLeviDescent, leviDescentAlgHom_apply, leviDescent_id_diagGL, halfModulus_apply,
    Units.blockModulusChar_id_diagGL s hϖ]

/-- **The normalized Satake transform is compatible with descent to a Levi subgroup.** Let `b` be a
monotone ranking with Levi subgroup `M`. The normalized constant terms of a spherical function `f`
on `GL_m(F)` are the values at the matrices `ϖ ^ a` of the normalized descent to the diagonal torus
of the normalized descent of `f` to `M`. -/
theorem normalizedLeviDescentLevi_normalizedLeviDescent_diagGL {b : m → α}
    (hb : Monotone b) (s : Aˣ) {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) (f : (integralGL 𝒪[F] F m).HeckeFunctionAlgebra A)
    (a : m → ℤ) :
    normalizedLeviDescentLevi (b' := id) (fun _ _ ↦ hb.reflect_lt) s (normalizedLeviDescent b s f)
        ⟨_, diagGL_mem_leviSubgroup id fun i ↦ ϖ ^ a i⟩ =
      ((s ^ (-∑ p : m × m with p.1 < p.2, (a p.1 - a p.2)) : Aˣ) : A) * constantTerm ϖ f a :=
  (DFunLike.congr_fun
    (normalizedLeviDescentLevi_normalizedLeviDescent (b' := id) (fun _ _ ↦ hb.reflect_lt) s f)
      _).trans (normalizedLeviDescent_id_diagGL s hϖ f a)

end Torus

end HeckeRing.GLn
