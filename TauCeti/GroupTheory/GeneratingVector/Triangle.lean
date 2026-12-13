/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.SurfaceKernel
public import TauCeti.GroupTheory.TriangleGroup.PermutationRepresentation
public import TauCeti.Combinatorics.PermutationTriple.GeometryType

/-!
# The triangle case of generating vectors

For a signature `σ = (0; m₁, m₂, m₃)` with three branch points and quotient genus `0`, the
signature group `Γ(σ)` is a triangle group, and a generating vector of `G` is a generating triple
`(c₁, c₂, c₃)` of elements of orders `m₁, m₂, m₃` with `c₁ * c₂ * c₃ = 1`.

The product relator of `Γ(σ)` is `C₁ * C₂ * C₃`, while that of `TauCeti.TriangleGroup a b c` is
`z * y * x`. The two are matched by reversing the generators: `Γ(0; m₁, m₂, m₃)` is isomorphic to
`TriangleGroup m₃ m₂ m₁` by `C₁ ↦ z`, `C₂ ↦ y`, `C₃ ↦ x`. The unreversed assignment `C₁ ↦ x` is in
general not even a homomorphism, since `x` has order dividing `m₃` and not `m₁`.

The same reversal identifies generating vectors in a permutation group with permutation triples,
whose relation is `σinf * σ1 * σ0 = 1`: the triple of a vector `(c₁, c₂, c₃)` is
`(σ0, σ1, σinf) = (c₃, c₂, c₁)`, so the branch points `0, 1, ∞` of a three-point cover carry the
periods `m₃, m₂, m₁`.

Throughout, the triangle signature is given by the hypotheses `σ.h = 0` and
`σ.periods = [a, b, c]`, as in `TauCeti.Signature.mu_eq_neg_orbifoldEulerChar`; the branch point
`j : Fin 3` of `(0; a, b, c)` is the index `Fin.cast _ j : Fin σ.r`.

## Main definitions

* `TauCeti.SignatureGroup.triangleEquiv`: the isomorphism
  `Γ(0; a, b, c) ≃* TriangleGroup c b a` sending `C₁, C₂, C₃` to `z, y, x`.
* `TauCeti.GenVector.triangleEquiv`: generating vectors of signature `(0; a, b, c)` are the
  generating triples of exact orders `a, b, c` with product one.
* `TauCeti.GenVector.toPermutationTriple`: the permutation triple `(c₃, c₂, c₁)` of a generating
  vector of signature `(0; a, b, c)` under a permutation representation.
* `TauCeti.PermutationTriple.toGenVector`: a permutation triple with order triple `(c, b, a)` is
  a generating vector of signature `(0; a, b, c)` of its monodromy group.

## Main results

* `TauCeti.GenVector.homEquiv_surfaceKernelHomEquiv_comp_triangleEquiv_symm`: through
  `TauCeti.SignatureGroup.triangleEquiv`, the surface-kernel epimorphism of a generating vector
  `(c₁, c₂, c₃)` sends `x, y, z` to `c₃, c₂, c₁`.
* `TauCeti.GenVector.monodromyGroup_toPermutationTriple`: the monodromy group of the triple is
  the image of the permutation representation; in particular it is `G` for `G ≤ S_n`.
* `TauCeti.GenVector.isConnected_toPermutationTriple_iff`: the triple is connected exactly when
  `n ≠ 0` and the image of the representation acts transitively.
* `TauCeti.GenVector.orderTriple_toPermutationTriple`: for a faithful representation the order
  triple is the reversed period triple `(c, b, a)`.
* `TauCeti.PermutationTriple.toPermutationTriple_toGenVector`: going from a triple to a vector of
  its monodromy group and back recovers the triple.

## References

* T. Breuer, *Characters and Automorphism Groups of Compact Riemann Surfaces*, LMS Lecture Note
  Series 280, Cambridge University Press, 2000, Theorem 3.2 and §3.3.
* E. Girondo, G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins d'Enfants*,
  LMS Student Texts 79, Cambridge University Press, 2012, §2.4 and §4.
-/

public section

namespace TauCeti

open scoped commutatorElement in
/-- For a signature of quotient genus `0` with three branch points, the left-hand side
`⁅a₁, b₁⁆ ⋯ ⁅a_h, b_h⁆ · c₁ ⋯ c_r` of the product relation is `c₁ * c₂ * c₃`. -/
private theorem rel_prod_of_h_eq_zero_of_r_eq_three {G : Type*} [Group G] {σ : Signature}
    (hh : σ.h = 0) (hr : σ.r = 3) (a b : Fin σ.h → G) (c : Fin σ.r → G) :
    (List.ofFn fun i ↦ ⁅a i, b i⁆).prod * (List.ofFn c).prod =
      c (Fin.cast hr.symm 0) * c (Fin.cast hr.symm 1) * c (Fin.cast hr.symm 2) := by
  rw [List.ofFn_eq_nil_iff.mpr hh, List.prod_nil, one_mul, List.ofFn_congr hr]
  simp [List.ofFn_succ, mul_assoc]

/-- A property of the branch points of a signature with three branch points holds at every branch
point once it holds at the three branch points `Fin.cast _ 0`, `Fin.cast _ 1`, `Fin.cast _ 2`. -/
private theorem forall_of_r_eq_three {σ : Signature} (hr : σ.r = 3) {P : Fin σ.r → Prop}
    (h₀ : P (Fin.cast hr.symm 0)) (h₁ : P (Fin.cast hr.symm 1)) (h₂ : P (Fin.cast hr.symm 2)) :
    ∀ j, P j := by
  intro j
  obtain ⟨j, rfl⟩ := (finCongr hr.symm).surjective j
  fin_cases j
  exacts [h₀, h₁, h₂]

/-- The range of a family indexed by the branch points of a signature with three branch points is
the set of its three values. -/
private theorem range_of_r_eq_three {α : Type*} {σ : Signature} (hr : σ.r = 3)
    (f : Fin σ.r → α) :
    Set.range f = {f (Fin.cast hr.symm 0), f (Fin.cast hr.symm 1), f (Fin.cast hr.symm 2)} := by
  rw [← (finCongr hr.symm).surjective.range_comp]
  ext x
  simp only [Set.mem_range, Function.comp_apply, finCongr_apply, Set.mem_insert_iff,
    Set.mem_singleton_iff, Fin.exists_fin_succ, Fin.exists_fin_zero]
  aesop

/-! ### The signature group of a triangle signature -/

namespace SignatureGroup

open TriangleGroup

variable {σ : Signature} {a b c : ℕ}

/-- The signature group `Γ(0; a, b, c)` is the triangle group `TriangleGroup c b a`, by the
isomorphism sending the peripheral generators `C₁, C₂, C₃` to `z, y, x`. The reversal matches the
product relator `C₁ * C₂ * C₃` of `Γ(σ)` with the relator `z * y * x` of the triangle group. -/
def triangleEquiv (hh : σ.h = 0) (hp : σ.periods = [a, b, c]) :
    SignatureGroup σ ≃* TriangleGroup c b a :=
  have hr := σ.r_eq_three_of_periods_eq hp
  MonoidHom.toMulEquiv
    (homEquiv.symm
      { a := fun i ↦ (Fin.cast hh i).elim0
        b := fun i ↦ (Fin.cast hh i).elim0
        c := fun j ↦ ![z c b a, y c b a, x c b a] (Fin.cast hr j)
        surface_relation := by
          rw [rel_prod_of_h_eq_zero_of_r_eq_three hh hr]
          simp
        c_pow := by
          refine forall_of_r_eq_three hr ?_ ?_ ?_ <;> simp [σ.m_cast_eq_of_periods_eq hp] })
    (lift (C (Fin.cast hr.symm 2)) (C (Fin.cast hr.symm 1)) (C (Fin.cast hr.symm 0))
      (by simpa [σ.m_cast_eq_of_periods_eq hp] using C_pow (σ := σ) (Fin.cast hr.symm 2))
      (by simpa [σ.m_cast_eq_of_periods_eq hp] using C_pow (σ := σ) (Fin.cast hr.symm 1))
      (by simpa [σ.m_cast_eq_of_periods_eq hp] using C_pow (σ := σ) (Fin.cast hr.symm 0))
      (by
        have h := surface_relation (σ := σ)
        rwa [rel_prod_of_h_eq_zero_of_r_eq_three hh hr] at h))
    (hom_ext (fun i ↦ (Fin.cast hh i).elim0) (fun i ↦ (Fin.cast hh i).elim0)
      (forall_of_r_eq_three hr (by simp) (by simp) (by simp)))
    (by ext <;> simp)

variable (hh : σ.h = 0) (hp : σ.periods = [a, b, c])

/-- `triangleEquiv` sends the peripheral generators `C₁, C₂, C₃` to `z, y, x`. -/
@[simp]
theorem triangleEquiv_C (j : Fin σ.r) :
    triangleEquiv hh hp (C j) =
      ![z c b a, y c b a, x c b a] (Fin.cast (σ.r_eq_three_of_periods_eq hp) j) :=
  homEquiv_symm_apply_C _ j

/-- The inverse of `triangleEquiv` sends `x` to the third peripheral generator `C₃`. -/
@[simp]
theorem triangleEquiv_symm_x :
    (triangleEquiv hh hp).symm (x c b a) = C (Fin.cast (σ.r_eq_three_of_periods_eq hp).symm 2) :=
  lift_x ..

/-- The inverse of `triangleEquiv` sends `y` to the second peripheral generator `C₂`. -/
@[simp]
theorem triangleEquiv_symm_y :
    (triangleEquiv hh hp).symm (y c b a) = C (Fin.cast (σ.r_eq_three_of_periods_eq hp).symm 1) :=
  lift_y ..

/-- The inverse of `triangleEquiv` sends `z` to the first peripheral generator `C₁`. -/
@[simp]
theorem triangleEquiv_symm_z :
    (triangleEquiv hh hp).symm (z c b a) = C (Fin.cast (σ.r_eq_three_of_periods_eq hp).symm 0) :=
  lift_z ..

end SignatureGroup

/-! ### Generating vectors of a triangle signature -/

namespace GenVector

variable {G : Type*} [Group G] {σ : Signature} {a b c : ℕ}

/-- The generating vectors of signature `(0; a, b, c)` are the generating triples `(c₁, c₂, c₃)`
of elements of orders exactly `a`, `b`, `c` with `c₁ * c₂ * c₃ = 1`, by reading off the branch
entries. -/
def triangleEquiv (hh : σ.h = 0) (hp : σ.periods = [a, b, c]) :
    GenVector G σ ≃
      {t : G × G × G // orderOf t.1 = a ∧ orderOf t.2.1 = b ∧ orderOf t.2.2 = c ∧
        t.1 * t.2.1 * t.2.2 = 1 ∧ Subgroup.closure {t.1, t.2.1, t.2.2} = ⊤} :=
  have hr := σ.r_eq_three_of_periods_eq hp
  have hempty : ∀ f : Fin σ.h → G, Set.range f = ∅ := fun f ↦
    Set.range_eq_empty_iff.mpr ⟨fun i ↦ (Fin.cast hh i).elim0⟩
  { toFun v := ⟨(v.c (Fin.cast hr.symm 0), v.c (Fin.cast hr.symm 1), v.c (Fin.cast hr.symm 2)),
      by simp [v.orderOf_c, σ.m_cast_eq_of_periods_eq hp],
      by simp [v.orderOf_c, σ.m_cast_eq_of_periods_eq hp],
      by simp [v.orderOf_c, σ.m_cast_eq_of_periods_eq hp],
      by
        have h := v.rel
        rwa [rel_prod_of_h_eq_zero_of_r_eq_three hh hr] at h,
      by
        have h := v.closure_eq_top
        simpa only [hempty, Set.empty_union, range_of_r_eq_three hr] using h⟩
    invFun t :=
      { a := fun i ↦ (Fin.cast hh i).elim0
        b := fun i ↦ (Fin.cast hh i).elim0
        c := fun j ↦ ![t.val.1, t.val.2.1, t.val.2.2] (Fin.cast hr j)
        rel := by
          rw [rel_prod_of_h_eq_zero_of_r_eq_three hh hr]
          simpa using t.property.2.2.2.1
        orderOf_c := by
          obtain ⟨h₁, h₂, h₃, -⟩ := t.property
          refine forall_of_r_eq_three hr ?_ ?_ ?_ <;> simpa [σ.m_cast_eq_of_periods_eq hp]
        closure_eq_top := by
          simp only [hempty, Set.empty_union, range_of_r_eq_three hr]
          simpa using t.property.2.2.2.2 }
    left_inv v := GenVector.ext (funext fun i ↦ (Fin.cast hh i).elim0)
      (funext fun i ↦ (Fin.cast hh i).elim0) <|
        funext (forall_of_r_eq_three hr (by simp) (by simp) (by simp))
    right_inv t := by
      ext <;> simp }

variable (hh : σ.h = 0) (hp : σ.periods = [a, b, c])

/-- The triple of a generating vector of signature `(0; a, b, c)` is its tuple of branch
entries `(c₁, c₂, c₃)`. -/
@[simp]
theorem triangleEquiv_apply (v : GenVector G σ) :
    (triangleEquiv hh hp v : G × G × G) =
      (v.c (Fin.cast (σ.r_eq_three_of_periods_eq hp).symm 0),
        v.c (Fin.cast (σ.r_eq_three_of_periods_eq hp).symm 1),
        v.c (Fin.cast (σ.r_eq_three_of_periods_eq hp).symm 2)) := (rfl)

/-- The generating vector of a triple has the triple as its branch entries. -/
@[simp]
theorem triangleEquiv_symm_apply_c
    (t : {t : G × G × G // orderOf t.1 = a ∧ orderOf t.2.1 = b ∧ orderOf t.2.2 = c ∧
      t.1 * t.2.1 * t.2.2 = 1 ∧ Subgroup.closure {t.1, t.2.1, t.2.2} = ⊤}) (j : Fin σ.r) :
    ((triangleEquiv hh hp).symm t).c j =
      ![t.val.1, t.val.2.1, t.val.2.2] (Fin.cast (σ.r_eq_three_of_periods_eq hp) j) := (rfl)

/-- Through `TauCeti.SignatureGroup.triangleEquiv`, the surface-kernel epimorphism of a
generating vector `(c₁, c₂, c₃)` of signature `(0; a, b, c)` is the homomorphism
`TriangleGroup c b a →* G` sending `x, y, z` to `c₃, c₂, c₁`: its triple under
`TauCeti.TriangleGroup.homEquiv` is the reversed branch triple. -/
theorem homEquiv_surfaceKernelHomEquiv_comp_triangleEquiv_symm (v : GenVector G σ) :
    (TriangleGroup.homEquiv ((surfaceKernelHomEquiv v).val.comp
        (SignatureGroup.triangleEquiv hh hp).symm.toMonoidHom) : G × G × G) =
      (v.c (Fin.cast (σ.r_eq_three_of_periods_eq hp).symm 2),
        v.c (Fin.cast (σ.r_eq_three_of_periods_eq hp).symm 1),
        v.c (Fin.cast (σ.r_eq_three_of_periods_eq hp).symm 0)) := by
  simp

/-! ### Permutation triples -/

open Equiv TriangleGroup

variable {n : ℕ} (ρ : G →* Perm (Fin n))

/-- The permutation triple `(σ0, σ1, σinf) = (c₃, c₂, c₁)` of a generating vector `(c₁, c₂, c₃)`
of signature `(0; a, b, c)`, under a permutation representation `ρ` of `G`: the triple of the
representation of `TriangleGroup c b a` obtained by composing `ρ` with the surface-kernel
epimorphism of the vector through `TauCeti.SignatureGroup.triangleEquiv`. For a permutation
group `G ≤ S_n`, take `ρ = G.subtype`. -/
def toPermutationTriple (v : GenVector G σ) : PermutationTriple n :=
  (permutationTripleEquiv (ρ.comp ((surfaceKernelHomEquiv v).val.comp
    (SignatureGroup.triangleEquiv hh hp).symm.toMonoidHom))).val

variable (v : GenVector G σ)

/-- Composing a permutation representation with the surface-kernel epimorphism of a generating
vector, read through `TauCeti.SignatureGroup.triangleEquiv`, does not change its range. -/
private theorem range_comp_surfaceKernelHomEquiv_comp_triangleEquiv_symm :
    (ρ.comp ((surfaceKernelHomEquiv v).val.comp
      (SignatureGroup.triangleEquiv hh hp).symm.toMonoidHom)).range = ρ.range := by
  have hs : Function.Surjective ((surfaceKernelHomEquiv v).val.comp
      (SignatureGroup.triangleEquiv hh hp).symm.toMonoidHom) :=
    (surfaceKernelHomEquiv v).surjective.comp (SignatureGroup.triangleEquiv hh hp).symm.surjective
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hs, ← MonoidHom.range_eq_map]

/-- The first component `σ0` of the permutation triple is the image of the third branch entry. -/
@[simp]
theorem toPermutationTriple_σ0 :
    (v.toPermutationTriple hh hp ρ).σ0 =
      ρ (v.c (Fin.cast (σ.r_eq_three_of_periods_eq hp).symm 2)) := by
  simp [toPermutationTriple]

/-- The second component `σ1` of the permutation triple is the image of the second branch
entry. -/
@[simp]
theorem toPermutationTriple_σ1 :
    (v.toPermutationTriple hh hp ρ).σ1 =
      ρ (v.c (Fin.cast (σ.r_eq_three_of_periods_eq hp).symm 1)) := by
  simp [toPermutationTriple]

/-- The third component `σinf` of the permutation triple is the image of the first branch
entry. -/
@[simp]
theorem toPermutationTriple_σinf :
    (v.toPermutationTriple hh hp ρ).σinf =
      ρ (v.c (Fin.cast (σ.r_eq_three_of_periods_eq hp).symm 0)) := by
  simp [toPermutationTriple]

/-- The monodromy group of the permutation triple of a generating vector is the image of the
permutation representation, since the branch entries generate `G`. -/
@[simp]
theorem monodromyGroup_toPermutationTriple :
    (v.toPermutationTriple hh hp ρ).monodromyGroup = ρ.range := by
  rw [toPermutationTriple, monodromyGroup_permutationTripleEquiv,
    range_comp_surfaceKernelHomEquiv_comp_triangleEquiv_symm]

/-- The permutation triple of a generating vector is connected exactly when there is at least one
sheet and the image of the permutation representation acts transitively on the sheets. -/
theorem isConnected_toPermutationTriple_iff :
    (v.toPermutationTriple hh hp ρ).IsConnected ↔
      n ≠ 0 ∧ MulAction.IsPretransitive ρ.range (Fin n) := by
  rw [toPermutationTriple, isConnected_permutationTripleEquiv_iff,
    range_comp_surfaceKernelHomEquiv_comp_triangleEquiv_symm]

/-- Under a faithful permutation representation, the order triple of the permutation triple of a
generating vector of signature `(0; a, b, c)` is the reversed period triple `(c, b, a)`: the
branch points `0, 1, ∞` carry the periods `c, b, a`. -/
theorem orderTriple_toPermutationTriple (hρ : Function.Injective ρ) :
    (v.toPermutationTriple hh hp ρ).orderTriple = (c, b, a) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [orderOf_injective ρ hρ, v.orderOf_c, σ.m_cast_eq_of_periods_eq hp]

end GenVector

namespace PermutationTriple

open Equiv

variable {n : ℕ} {σ : Signature} {a b c : ℕ}

/-- A permutation triple `(σ0, σ1, σinf)` with order triple `(c, b, a)` gives the generating
vector `(σinf, σ1, σ0)` of its monodromy group with signature `(0; a, b, c)`. -/
def toGenVector (t : PermutationTriple n) (hh : σ.h = 0) (hp : σ.periods = [a, b, c])
    (ht : t.orderTriple = (c, b, a)) : GenVector t.monodromyGroup σ :=
  (GenVector.triangleEquiv hh hp).symm
    ⟨(⟨t.σinf, t.σinf_mem_monodromyGroup⟩, ⟨t.σ1, t.σ1_mem_monodromyGroup⟩,
        ⟨t.σ0, t.σ0_mem_monodromyGroup⟩), by
      simp only [Prod.ext_iff, orderTriple_σ0, orderTriple_σ1, orderTriple_σinf] at ht
      obtain ⟨h₀, h₁, h₂⟩ := ht
      exact ⟨by rw [Subgroup.orderOf_mk, h₂], by rw [Subgroup.orderOf_mk, h₁],
        by rw [Subgroup.orderOf_mk, h₀], Subtype.ext t.product_eq_one,
        top_le_iff.mp <| (closure_pair_mk_eq_top t).ge.trans <|
          Subgroup.closure_mono <| by simp [Set.insert_subset_iff]⟩⟩

variable (t : PermutationTriple n) (hh : σ.h = 0) (hp : σ.periods = [a, b, c])
  (ht : t.orderTriple = (c, b, a))

/-- The branch entries of the generating vector of a permutation triple are `σinf, σ1, σ0`. -/
@[simp]
theorem coe_toGenVector_c (j : Fin σ.r) :
    ((t.toGenVector hh hp ht).c j : Perm (Fin n)) =
      ![t.σinf, t.σ1, t.σ0] (Fin.cast (σ.r_eq_three_of_periods_eq hp) j) := by
  revert j
  refine forall_of_r_eq_three (σ.r_eq_three_of_periods_eq hp) ?_ ?_ ?_ <;> simp [toGenVector]

/-- The permutation triple of the generating vector of a permutation triple, under the inclusion
of its monodromy group, is the triple itself. -/
@[simp]
theorem toPermutationTriple_toGenVector :
    (t.toGenVector hh hp ht).toPermutationTriple hh hp t.monodromyGroup.subtype = t := by
  simp only [Prod.ext_iff, orderTriple_σ0, orderTriple_σ1, orderTriple_σinf] at ht
  convert TriangleGroup.permutationTripleEquiv_toPerm t (ht.1 ▸ pow_orderOf_eq_one t.σ0)
    (ht.2.1 ▸ pow_orderOf_eq_one t.σ1) (ht.2.2 ▸ pow_orderOf_eq_one t.σinf) using 2
  ext <;> simp

end PermutationTriple

end TauCeti
