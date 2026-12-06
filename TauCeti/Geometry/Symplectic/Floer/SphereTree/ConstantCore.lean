/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# The constant core of the Morse zero face of the PSS inverse family

The Morse-side PSS inverse identity compares the composite of the two PSS maps of a Morse function
`f` on a closed symplectic manifold `X` of real dimension `d` with the identity of the Morse
complex. At the end of its one-parameter family the configurations are pseudoholomorphic spheres
with two marked points, the first constrained to the unstable manifold `W^u(p)` and the second to
the stable manifold `W^s(q)` of critical points `p` and `q`. The nonconstant spheres are excluded
by a dimension count (`TauCeti.Geometry.Symplectic.Floer.SphereTree.PSSInverse`); what remains is
the constant sphere at `p = q`, whose contribution must be exactly the identity of the Morse
complex. This file treats the linear algebra of that **constant core**.

On a constant sphere the Cauchy–Riemann operator has kernel the tangent space `V = T_p X`, the
constant vector fields, and zero cokernel. The two Morse constraints add the tangent spaces `U` of
`W^u(p)` and `S` of `W^s(p)` at `p`, two subspaces of `V`, and match their vectors with the value
of the sphere at the two marked points. With domain order `U ⊕ V ⊕ S` and target order `V ⊕ V`,
the first factor of the target for the pole on `W^u(p)` and the second for the pole on `W^s(p)`,
the linearized matching is

`(u, v, s) ↦ (u - v, v - s)`

(`Submodule.constantCoreMatching`). Its kernel is `U ⊓ S` and its range consists of the pairs
whose sum lies in `U ⊔ S` (`Submodule.kerConstantCoreMatchingEquiv`,
`Submodule.mem_range_constantCoreMatching`), so it is bijective exactly when `U` and `S` are
complementary (`Submodule.bijective_constantCoreMatching_iff`): this is the transversality of
`W^u(p)` and `W^s(p)`, which meet only at `p`, and it makes the constant core an isolated, regular
solution.

Its orientation sign is computed on exterior products. Orient `U`, `S` and `V` by families `a`,
`c` and `b`, with `k` and `m` vectors, `k + m = n = dim V`, so that the domain carries the
orientation of `a`, then `b`, then `c`, and the target that of `a` followed by `c` on the first
copy of `V`, then `b` on the second. Then the matching map multiplies these exterior products by
`(-1)^(m (n + 1))` (`Submodule.ιMulti_constantCoreMatching`). For `n` even, the case of a
symplectic manifold with `n = 2 dim_ℂ X`, this is `(-1)^m = (-1)^k`, with `k` the Morse index of
`p` (`Submodule.ιMulti_constantCoreMatching_of_even`): when `a` followed by `c` is positive for the
orientation of `V` given by `b`, the matching map has determinant `(-1)^k`. In the orientation
conventions of the PSS inverse family, reading the count functional as an operator on the Morse
complex contributes a further `(-1)^(k - n)` and the family a fixed factor `(-1)^n`; the three
signs multiply to `+1` for every index `k`, which is how the constant core gives the identity.

The proof composes the matching map with the automorphism `(x, y) ↦ (x + y, y - π_S (x + y))`
of `V × V`, where `π_S` is the projection onto `S` along `U`. It is a shear followed by a map
fixing the first factor, so it has determinant one, and it carries the images of `a`, `b` and `c`
to `(a, 0)`, `(0, b)` and `(-c, 0)`; reordering these exterior products gives the sign.

## Main definitions

* `Submodule.constantCoreMatching`: the matching map `(u, v, s) ↦ (u - v, v - s)` of two
  submodules `U` and `S` of `V`, from `U × V × S` to `V × V`.
* `Submodule.kerConstantCoreMatchingEquiv`: its kernel is `U ⊓ S`.

## Main results

* `Submodule.mem_range_constantCoreMatching`: its range is the pairs whose sum lies in `U ⊔ S`.
* `Submodule.injective_constantCoreMatching_iff`,
  `Submodule.surjective_constantCoreMatching_iff`, `Submodule.bijective_constantCoreMatching_iff`:
  it is injective, surjective or bijective exactly when `U` and `S` are disjoint, codisjoint or
  complementary.
* `Submodule.ιMulti_constantCoreMatching`: on exterior products of oriented families it is
  multiplication by `(-1)^(m (dim V + 1))`, and by `(-1)^k` in even dimension
  (`Submodule.ιMulti_constantCoreMatching_of_even`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and Symplectic Geometry*, Publ. Newton Inst. 8, Cambridge University
  Press, 1996, 171–200.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 12.1 and Appendix A.2.
-/

public section

open LinearMap ExteriorAlgebra Module

namespace Submodule

section Ring

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (U S : Submodule R V)

/-- **The constant-core matching map** `(u, v, s) ↦ (u - v, v - s)` of two submodules `U` and `S`
of `V`, from `U × V × S` to `V × V`. It is the linearized matching of the value `v` of a constant
sphere with a vector `u` of the unstable space `U` at the first marked point and a vector `s` of
the stable space `S` at the second. -/
def constantCoreMatching : U × V × S →ₗ[R] V × V :=
  (U.subtype ∘ₗ LinearMap.fst R U (V × S) - LinearMap.fst R V S ∘ₗ LinearMap.snd R U (V × S)).prod
    (LinearMap.fst R V S ∘ₗ LinearMap.snd R U (V × S) -
      S.subtype ∘ₗ LinearMap.snd R V S ∘ₗ LinearMap.snd R U (V × S))

@[simp]
theorem constantCoreMatching_apply (x : U × V × S) :
    U.constantCoreMatching S x = ((x.1 : V) - x.2.1, x.2.1 - x.2.2) :=
  (rfl)

/-- A triple lies in the kernel of the matching map exactly when its three vectors agree. -/
theorem mem_ker_constantCoreMatching {x : U × V × S} :
    x ∈ ker (U.constantCoreMatching S) ↔ (x.1 : V) = x.2.1 ∧ x.2.1 = x.2.2 := by
  simp [Prod.ext_iff, sub_eq_zero]

/-- **The kernel of the matching map is `U ⊓ S`**: a matched triple is `(v, v, v)` for a vector `v`
of both submodules, read off from its middle vector. -/
def kerConstantCoreMatchingEquiv : ker (U.constantCoreMatching S) ≃ₗ[R] ↥(U ⊓ S) where
  toFun x := ⟨x.val.2.1, by
    obtain ⟨h₁, h₂⟩ := (U.mem_ker_constantCoreMatching S).mp x.property
    exact ⟨h₁ ▸ x.val.1.property, h₂ ▸ x.val.2.2.property⟩⟩
  invFun v := ⟨((⟨v, (mem_inf.mp v.property).1⟩ : U), (v : V),
      (⟨v, (mem_inf.mp v.property).2⟩ : S)),
    (U.mem_ker_constantCoreMatching S).mpr ⟨rfl, rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    obtain ⟨h₁, h₂⟩ := (U.mem_ker_constantCoreMatching S).mp x.property
    exact Subtype.ext (Prod.ext (Subtype.ext h₁.symm) (Prod.ext rfl (Subtype.ext h₂)))
  right_inv _ := rfl

@[simp]
theorem coe_kerConstantCoreMatchingEquiv_apply (x : ker (U.constantCoreMatching S)) :
    (U.kerConstantCoreMatchingEquiv S x : V) = x.val.2.1 :=
  (rfl)

@[simp]
theorem coe_kerConstantCoreMatchingEquiv_symm_apply (v : ↥(U ⊓ S)) :
    ((U.kerConstantCoreMatchingEquiv S).symm v : U × V × S) =
      ((⟨v, (mem_inf.mp v.property).1⟩ : U), (v : V), (⟨v, (mem_inf.mp v.property).2⟩ : S)) :=
  (rfl)

/-- **The range of the matching map** consists of the pairs `(y, z)` with `y + z ∈ U ⊔ S`: the sum
of `u - v` and `v - s` is `u - s`, and conversely `y + z = u + s'` is matched by
`(u, u - y, -s')`. -/
theorem mem_range_constantCoreMatching {y : V × V} :
    y ∈ range (U.constantCoreMatching S) ↔ y.1 + y.2 ∈ U ⊔ S := by
  constructor
  · rintro ⟨x, rfl⟩
    simpa [sub_add_sub_cancel] using
      sub_mem (mem_sup_left x.1.property) (mem_sup_right x.2.2.property)
  · intro hy
    obtain ⟨u, hu, s, hs, hus⟩ := mem_sup.1 hy
    refine ⟨(⟨u, hu⟩, u - y.1, ⟨-s, neg_mem hs⟩), Prod.ext ?_ ?_⟩
    · simp
    · simp only [constantCoreMatching_apply, sub_neg_eq_add]
      rw [sub_add_eq_add_sub, hus, add_sub_cancel_left]

/-- The matching map is injective exactly when `U` and `S` meet only in zero. -/
theorem injective_constantCoreMatching_iff :
    Function.Injective (U.constantCoreMatching S) ↔ Disjoint U S := by
  rw [← ker_eq_bot, disjoint_iff, ← Submodule.subsingleton_iff_eq_bot (p := U ⊓ S),
    ← (U.kerConstantCoreMatchingEquiv S).subsingleton_congr, Submodule.subsingleton_iff_eq_bot]

/-- The matching map is surjective exactly when `U` and `S` span `V`. -/
theorem surjective_constantCoreMatching_iff :
    Function.Surjective (U.constantCoreMatching S) ↔ Codisjoint U S := by
  rw [← range_eq_top, codisjoint_iff, eq_top_iff, eq_top_iff]
  constructor
  · intro h w _
    simpa using (U.mem_range_constantCoreMatching S).1 (h (mem_top (x := (w, 0))))
  · intro h y _
    exact (U.mem_range_constantCoreMatching S).2 (h mem_top)

/-- **The constant core is regular exactly under transversality**: the matching map is bijective
exactly when `U` and `S` are complementary. -/
theorem bijective_constantCoreMatching_iff :
    Function.Bijective (U.constantCoreMatching S) ↔ IsCompl U S := by
  rw [Function.Bijective, injective_constantCoreMatching_iff,
    surjective_constantCoreMatching_iff, isCompl_iff]

end Ring

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {U S : Submodule R V}

/-- The automorphism `(x, y) ↦ (x + y, y - π_S (x + y))` of `V × V`, with `π_S` the projection
onto `S` along `U`, which straightens the images of the matching map. -/
private noncomputable def constantCoreStraightening (h : IsCompl U S) : V × V →ₗ[R] V × V :=
  (LinearMap.fst R V V).prod
      (LinearMap.snd R V V - S.projection U h.symm ∘ₗ LinearMap.fst R V V) ∘ₗ
    ((LinearMap.id : V →ₗ[R] V).shear : V × V →ₗ[R] V × V)

private theorem constantCoreStraightening_apply (h : IsCompl U S) (z : V × V) :
    constantCoreStraightening h z = (z.1 + z.2, z.2 - S.projection U h.symm (z.1 + z.2)) := by
  simp [constantCoreStraightening]

private theorem det_constantCoreStraightening [Module.Free R V] [Module.Finite R V]
    (h : IsCompl U S) : LinearMap.det (constantCoreStraightening (R := R) h) = 1 := by
  rw [constantCoreStraightening, LinearMap.det_comp, LinearMap.det_coe_shear, mul_one,
    LinearMap.det_eq_det_snd_comp_comp_inr fun z ↦ rfl]
  convert LinearMap.det_id
  ext v
  simp

variable [Module.Free R V] [Module.Finite R V]

/-- **The determinant of the constant-core matching map.** Let `U` and `S` be complementary
submodules of a finite free module `V` of rank `n`, and `a`, `b`, `c` families of `k` vectors of
`U`, `n` vectors of `V` and `m` vectors of `S`, with `k + m = n`. Then the matching map
`(u, v, s) ↦ (u - v, v - s)` sends the exterior product of `a`, then `b`, then `c` in
`U × V × S` to `(-1)^(m (n + 1))` times the exterior product in `V × V` of `a` followed by `c` in
the first factor and then `b` in the second. -/
theorem ιMulti_constantCoreMatching (h : IsCompl U S) {k m : ℕ} (hkm : k + m = finrank R V)
    (a : Fin k → U) (b : Fin (finrank R V) → V) (c : Fin m → S) :
    ιMulti R _ (U.constantCoreMatching S ∘
        Fin.append (fun i ↦ (a i, 0, 0)) (Fin.append (fun j ↦ (0, b j, 0)) fun l ↦ (0, 0, c l))) =
      ((-1 : ℤˣ) ^ (m * (finrank R V + 1))) •
        ιMulti R _ (Fin.append (Fin.append (fun i ↦ ((a i : V), (0 : V))) fun l ↦ ((c l : V), 0))
          fun j ↦ (0, b j)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R (ExteriorAlgebra R (V × V))
    exact Subsingleton.elim _ _
  -- The straightening automorphism has determinant one, so it preserves top exterior products.
  have hlen : k + (finrank R V + m) = finrank R (V × V) := by
    rw [Module.finrank_prod]
    omega
  have hT (w : Fin (k + (finrank R V + m)) → V × V) :
      ιMulti R _ (constantCoreStraightening h ∘ w) = ιMulti R _ w := by
    rw [← TauCeti.ExteriorAlgebra.ιMulti_comp_cast hlen.symm, Function.comp_assoc,
      LinearMap.ιMulti_comp_eq_det_smul, det_constantCoreStraightening, one_smul,
      TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
  -- It carries the images of `a`, `b` and `c` to `(a, 0)`, `(0, b)` and `(-c, 0)`.
  have hfam : constantCoreStraightening h ∘ (U.constantCoreMatching S ∘
      Fin.append (fun i ↦ (a i, 0, 0)) (Fin.append (fun j ↦ (0, b j, 0)) fun l ↦ (0, 0, c l))) =
      Fin.append (fun i ↦ ((a i : V), (0 : V)))
        (Fin.append (fun j ↦ ((0 : V), b j)) fun l ↦ (-(c l : V), (0 : V))) := by
    funext i
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ Fin.addCases (fun j ↦ ?_) (fun l ↦ ?_) j) i <;>
      simp [constantCoreStraightening_apply, projection_apply_right h.symm,
        projection_apply_left h.symm]
  -- Negating the `m` vectors of `c` contributes `(-1)^m`.
  have hneg : ιMulti R m (fun l ↦ (-(c l : V), (0 : V))) =
      ((-1 : ℤˣ) ^ m) • ιMulti R m (fun l ↦ ((c l : V), (0 : V))) := by
    have : (fun l ↦ (-(c l : V), (0 : V))) = fun l ↦ (-1 : R) • ((c l : V), (0 : V)) := by
      funext l
      simp
    rw [this, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Units.smul_def, ← Int.cast_smul_eq_zsmul R]
    simp
  -- Moving the `m` vectors of `c` past the `n` vectors of `b` contributes `(-1)^(m n)`.
  rw [← hT, hfam, ← ιMulti_mul_ιMulti, ← ιMulti_mul_ιMulti, hneg, mul_smul_comm, mul_smul_comm,
    ιMulti_mul_ιMulti_anticomm (R := R) (u := fun j ↦ ((0 : V), b j)), mul_smul_comm, smul_smul,
    ← ιMulti_mul_ιMulti, ← ιMulti_mul_ιMulti, mul_assoc, ← pow_add]
  congr 2
  ring

/-- **The constant core is counted with the Morse index sign.** In even rank `n`, the case of the
tangent space of a symplectic manifold, the matching map multiplies the exterior products of
`ιMulti_constantCoreMatching` by `(-1)^k`, where `k` is the number of vectors in `U`, the Morse
index of the critical point. -/
theorem ιMulti_constantCoreMatching_of_even (h : IsCompl U S) (hn : Even (finrank R V))
    {k m : ℕ} (hkm : k + m = finrank R V) (a : Fin k → U) (b : Fin (finrank R V) → V)
    (c : Fin m → S) :
    ιMulti R _ (U.constantCoreMatching S ∘
        Fin.append (fun i ↦ (a i, 0, 0)) (Fin.append (fun j ↦ (0, b j, 0)) fun l ↦ (0, 0, c l))) =
      ((-1 : ℤˣ) ^ k) •
        ιMulti R _ (Fin.append (Fin.append (fun i ↦ ((a i : V), (0 : V))) fun l ↦ ((c l : V), 0))
          fun j ↦ (0, b j)) := by
  rw [ιMulti_constantCoreMatching h hkm, mul_comm, pow_mul, hn.add_one.neg_one_pow,
    Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two (-1) k]
  obtain ⟨r, hr⟩ := hn
  rw [show m % 2 = k % 2 by omega]

end CommRing

end Submodule
