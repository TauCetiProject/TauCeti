/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Units
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ReducedK1
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.AlgebraicK1
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1

/-!
# The Whitehead group of a group

The integral group ring `ℤ[G]` of a group `G` has the obvious units `±g`, for `g ∈ G`: these are
the units `MonoidAlgebra.unitsSingle (s, toUnits g)` with `s ∈ ℤˣ`. The **Whitehead group** of `G`
is the quotient of the algebraic `K₁` of `ℤ[G]` by the classes of these trivial units,

  `Wh(G) = K₁(ℤ[G]) / {[±g] : g ∈ G}`.

It is the group in which the torsion of a homotopy equivalence of finite CW complexes with
fundamental group `G`, and that of an h-cobordism, take their values: a based free `ℤ[G]`-module
coming from the cells of a universal cover has a basis which is only defined up to trivial units.
Like `TauCeti.AlgebraicK1`, it is written multiplicatively. Since `-1` is a trivial unit, the
projection from `K₁(ℤ[G])` factors through the reduced `K₁` group `K₁(ℤ[G]) / ⟨[-1]⟩`, in which
the torsion of a based chain complex takes its values.

A group homomorphism `φ : G →* H` sends trivial units to trivial units, so `Wh` is a functor.
Homomorphisms which are conjugate in `H` induce the same map, so that inner automorphisms act
trivially; this is why the Whitehead group of a fundamental group does not depend on the base
point. The Whitehead group of the trivial group is trivial, because `K₁(ℤ) = {±1}`.

## Main definitions

* `TauCeti.trivialUnitsSubgroup`: the subgroup `{[±g]}` of `K₁(ℤ[G])`.
* `TauCeti.WhiteheadGroup`: the Whitehead group `Wh(G)`.
* `TauCeti.WhiteheadGroup.mk`: the projection `K₁(ℤ[G]) →* Wh(G)`.
* `TauCeti.WhiteheadGroup.lift`: the universal property of `Wh(G)`.
* `TauCeti.WhiteheadGroup.ofReducedK1`: the projection from the reduced `K₁` of `ℤ[G]` to
  `Wh(G)`.
* `TauCeti.WhiteheadGroup.map`, `TauCeti.WhiteheadGroup.mapEquiv`: functoriality.

## Main results

* `TauCeti.WhiteheadGroup.mk_eq_one_iff`: a class of `K₁(ℤ[G])` is trivial in `Wh(G)` exactly when
  it is the class of some `±g`.
* `TauCeti.WhiteheadGroup.mk_eq_mk_iff`: two classes of `K₁(ℤ[G])` agree in `Wh(G)` exactly when
  they differ by the class of some `±g`.
* `TauCeti.WhiteheadGroup.map_eq_map_of_eq_conj`, `TauCeti.WhiteheadGroup.map_conj`: conjugate
  homomorphisms induce the same map, and inner automorphisms induce the identity.
* `TauCeti.WhiteheadGroup.instSubsingleton`: the Whitehead group of the trivial group is trivial.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), 358–426, §6.
* M. M. Cohen, *A Course in Simple-Homotopy Theory*, Graduate Texts in Mathematics 10 (1973),
  Chapter III.
-/

public section

noncomputable section

namespace TauCeti

variable {G H K : Type*} [Group G] [Group H] [Group K]

variable (G) in
/-- The subgroup of `K₁(ℤ[G])` formed by the classes of the **trivial units** `±g`, `g ∈ G`, of
the integral group ring. -/
def trivialUnitsSubgroup : Subgroup (AlgebraicK1 (MonoidAlgebra ℤ G)) :=
  ((AlgebraicK1.ofUnits (MonoidAlgebra ℤ G)).comp MonoidAlgebra.unitsSingle).range

/-- A class lies in the subgroup of trivial units exactly when it is the class of `±g` for some
sign and some `g ∈ G`. -/
theorem mem_trivialUnitsSubgroup_iff {x : AlgebraicK1 (MonoidAlgebra ℤ G)} :
    x ∈ trivialUnitsSubgroup G ↔ ∃ (s : ℤˣ) (g : G),
      AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (MonoidAlgebra.unitsSingle (s, toUnits g)) = x := by
  simp [trivialUnitsSubgroup, toUnits.surjective.exists]

/-- The class of a trivial unit lies in the subgroup of trivial units. -/
@[simp]
theorem ofUnits_unitsSingle_mem_trivialUnitsSubgroup (p : ℤˣ × Gˣ) :
    AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (MonoidAlgebra.unitsSingle p) ∈
      trivialUnitsSubgroup G :=
  ⟨p, rfl⟩

variable (G) in
/-- The **Whitehead group** `Wh(G) = K₁(ℤ[G]) / {[±g] : g ∈ G}` of a group `G`: the algebraic `K₁`
of the integral group ring modulo the classes of the trivial units. It is written
multiplicatively. -/
abbrev WhiteheadGroup : Type _ :=
  AlgebraicK1 (MonoidAlgebra ℤ G) ⧸ trivialUnitsSubgroup G

namespace WhiteheadGroup

variable (G) in
/-- The projection `K₁(ℤ[G]) →* Wh(G)`. -/
def mk : AlgebraicK1 (MonoidAlgebra ℤ G) →* WhiteheadGroup G :=
  QuotientGroup.mk' _

/-- The projection sends `x` to its coset in the quotient `K₁(ℤ[G]) / {[±g]}`. It rewrites `mk` into
the form used by Mathlib's lemmas on quotient groups; `mk G x` is the normal form for `simp`. -/
theorem mk_apply (x : AlgebraicK1 (MonoidAlgebra ℤ G)) :
    mk G x = (QuotientGroup.mk x : WhiteheadGroup G) :=
  (rfl)

/-- Every element of the Whitehead group is the class of an element of `K₁(ℤ[G])`. -/
theorem mk_surjective : Function.Surjective (mk G) :=
  QuotientGroup.mk'_surjective _

variable (G) in
/-- The kernel of `K₁(ℤ[G]) → Wh(G)` is the subgroup of trivial units. -/
@[simp]
theorem ker_mk : (mk G).ker = trivialUnitsSubgroup G :=
  QuotientGroup.ker_mk' _

/-- A class of `K₁(ℤ[G])` is trivial in the Whitehead group exactly when it is the class of a
trivial unit `±g`. -/
theorem mk_eq_one_iff {x : AlgebraicK1 (MonoidAlgebra ℤ G)} :
    mk G x = 1 ↔ ∃ (s : ℤˣ) (g : G),
      AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (MonoidAlgebra.unitsSingle (s, toUnits g)) = x := by
  exact MonoidHom.mem_ker.symm.trans (by rw [ker_mk, mem_trivialUnitsSubgroup_iff])

/-- Trivial units have trivial class in the Whitehead group. -/
@[simp]
theorem mk_ofUnits_unitsSingle (p : ℤˣ × Gˣ) :
    mk G (AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (MonoidAlgebra.unitsSingle p)) = 1 := by
  rw [← MonoidHom.mem_ker, ker_mk]
  exact ofUnits_unitsSingle_mem_trivialUnitsSubgroup p

/-- Two classes of `K₁(ℤ[G])` agree in the Whitehead group exactly when they differ by the class of
a trivial unit `±g`. -/
theorem mk_eq_mk_iff {x y : AlgebraicK1 (MonoidAlgebra ℤ G)} :
    mk G x = mk G y ↔ ∃ (s : ℤˣ) (g : G),
      x * AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (MonoidAlgebra.unitsSingle (s, toUnits g)) =
        y :=
  (QuotientGroup.mk'_eq_mk' _).trans (by simp [mem_trivialUnitsSubgroup_iff])

/-- Homomorphisms out of the Whitehead group agree when they agree on `K₁(ℤ[G])`. -/
@[ext high]
theorem hom_ext {A : Type*} [Monoid A] {f g : WhiteheadGroup G →* A}
    (h : f.comp (mk G) = g.comp (mk G)) : f = g :=
  QuotientGroup.monoidHom_ext _ h

/-- The **universal property of the Whitehead group**: a homomorphism out of `K₁(ℤ[G])` which
is trivial on the trivial units induces a homomorphism out of `Wh(G)`. -/
def lift {A : Type*} [Monoid A] (f : AlgebraicK1 (MonoidAlgebra ℤ G) →* A)
    (hf : ∀ p, f (AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (MonoidAlgebra.unitsSingle p)) = 1) :
    WhiteheadGroup G →* A :=
  QuotientGroup.lift _ f <| by
    rintro _ ⟨p, rfl⟩
    exact hf p

/-- The homomorphism induced by `f` sends the class of `x` to `f x`. -/
@[simp]
theorem lift_mk {A : Type*} [Monoid A] (f : AlgebraicK1 (MonoidAlgebra ℤ G) →* A)
    (hf : ∀ p, f (AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (MonoidAlgebra.unitsSingle p)) = 1)
    (x : AlgebraicK1 (MonoidAlgebra ℤ G)) : lift f hf (mk G x) = f x :=
  (rfl)

/-- The class of `-1` is trivial in the Whitehead group. -/
@[simp]
theorem mk_ofUnits_neg_one : mk G (AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (-1)) = 1 := by
  have h : MonoidAlgebra.unitsSingle ((-1 : ℤˣ), (1 : Gˣ)) = -1 :=
    Units.ext (by simp [MonoidAlgebra.coe_unitsSingle, MonoidAlgebra.one_def])
  rw [← h, mk_ofUnits_unitsSingle]

variable (G) in
/-- The projection to `Wh(G)` from the reduced `K₁` of the integral group ring: the projection
from `K₁(ℤ[G])` kills the class of `-1`. -/
def ofReducedK1 : ReducedK1 (MonoidAlgebra ℤ G) →* WhiteheadGroup G :=
  ReducedK1.lift (mk G) mk_ofUnits_neg_one

/-- The projection from the reduced `K₁` sends the class of `x ∈ K₁(ℤ[G])` to its class. -/
@[simp]
theorem ofReducedK1_mk (x : AlgebraicK1 (MonoidAlgebra ℤ G)) :
    ofReducedK1 G (ReducedK1.mk (MonoidAlgebra ℤ G) x) = mk G x :=
  ReducedK1.lift_mk ..

/-- Every element of the Whitehead group is the class of an element of the reduced `K₁`. -/
theorem ofReducedK1_surjective : Function.Surjective (ofReducedK1 G) := fun y ↦ by
  obtain ⟨x, rfl⟩ := mk_surjective y
  exact ⟨ReducedK1.mk _ x, ofReducedK1_mk x⟩

/-! ### Functoriality -/

/-- The homomorphism of Whitehead groups induced by a group homomorphism `φ : G →* H`, through the
ring homomorphism `ℤ[G] →+* ℤ[H]`, which sends `±g` to `±φ(g)`. -/
def map (φ : G →* H) : WhiteheadGroup G →* WhiteheadGroup H :=
  lift ((mk H).comp (AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ φ))) fun p ↦ by
    rw [MonoidHom.comp_apply, AlgebraicK1.map_ofUnits,
      MonoidAlgebra.units_map_mapDomainRingHom_unitsSingle, mk_ofUnits_unitsSingle]

/-- The induced homomorphism of Whitehead groups is induced by that of algebraic `K₁`. -/
@[simp]
theorem map_mk (φ : G →* H) (x : AlgebraicK1 (MonoidAlgebra ℤ G)) :
    map φ (mk G x) = mk H (AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ φ) x) :=
  lift_mk ..

/-- The projection from the reduced `K₁` is natural: it commutes with the homomorphisms induced
by `φ : G →* H` on the reduced `K₁` of the integral group rings and on the Whitehead groups. -/
@[simp]
theorem map_ofReducedK1 (φ : G →* H) (x : ReducedK1 (MonoidAlgebra ℤ G)) :
    map φ (ofReducedK1 G x) =
      ofReducedK1 H (ReducedK1.map (MonoidAlgebra.mapDomainRingHom ℤ φ) x) := by
  obtain ⟨x, rfl⟩ := ReducedK1.mk_surjective x
  simp

variable (G) in
/-- The identity homomorphism induces the identity of the Whitehead group. -/
@[simp]
theorem map_id : map (MonoidHom.id G) = MonoidHom.id (WhiteheadGroup G) := by
  refine hom_ext (MonoidHom.ext fun x ↦ ?_)
  simp

/-- The Whitehead group is functorial. -/
theorem map_comp (ψ : H →* K) (φ : G →* H) : map (ψ.comp φ) = (map ψ).comp (map φ) := by
  refine hom_ext (MonoidHom.ext fun x ↦ ?_)
  simp [MonoidAlgebra.mapDomainRingHom_comp]

/-- Applying the homomorphisms of Whitehead groups induced by `φ` and then `ψ` is applying the one
induced by `ψ.comp φ`. -/
@[simp]
theorem map_map (ψ : H →* K) (φ : G →* H) (x : WhiteheadGroup G) :
    map ψ (map φ x) = map (ψ.comp φ) x := by
  rw [map_comp, MonoidHom.comp_apply]

/-- Isomorphic groups have isomorphic Whitehead groups. -/
def mapEquiv (e : G ≃* H) : WhiteheadGroup G ≃* WhiteheadGroup H :=
  MonoidHom.toMulEquiv (map (e : G →* H)) (map (e.symm : H →* G))
    (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)

/-- The isomorphism of Whitehead groups induced by an isomorphism of groups is the induced
homomorphism. -/
@[simp]
theorem mapEquiv_apply (e : G ≃* H) (x : WhiteheadGroup G) :
    mapEquiv e x = map (e : G →* H) x :=
  (rfl)

/-- The inverse of the isomorphism induced by `e` is induced by the inverse of `e`. -/
@[simp]
theorem mapEquiv_symm (e : G ≃* H) : (mapEquiv e).symm = mapEquiv e.symm :=
  (rfl)

variable (G) in
/-- The identity isomorphism induces the identity of the Whitehead group. -/
@[simp]
theorem mapEquiv_refl : mapEquiv (MulEquiv.refl G) = MulEquiv.refl (WhiteheadGroup G) := by
  ext x
  simp

/-- The isomorphism of Whitehead groups induced by a composite is the composite of the induced
isomorphisms. -/
theorem mapEquiv_trans (e : G ≃* H) (f : H ≃* K) :
    mapEquiv (e.trans f) = (mapEquiv e).trans (mapEquiv f) := by
  ext x
  simp

/-! ### Conjugation -/

/-- **Conjugate homomorphisms induce the same map of Whitehead groups.** -/
theorem map_eq_map_of_eq_conj {φ ψ : G →* H} (h : H) (hψ : ∀ g, ψ g = h * φ g * h⁻¹) :
    map ψ = map φ := by
  refine hom_ext (MonoidHom.ext fun x ↦ ?_)
  have hK : AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ ψ) =
      AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ φ) := by
    refine AlgebraicK1.map_eq_map_of_eq_conj (MonoidAlgebra.unitsSingle (1, toUnits h))
      fun a ↦ ?_
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add, add_mul]
    | single g n => simp [hψ, MonoidAlgebra.single_mul_single]
  simp [hK]

/-- **Inner automorphisms act trivially on the Whitehead group.** -/
@[simp]
theorem map_conj (h : G) :
    map (MulAut.conj h : G →* G) = MonoidHom.id (WhiteheadGroup G) := by
  rw [← map_id]
  exact map_eq_map_of_eq_conj h fun g ↦ by simp

/-! ### The trivial group -/

/-- **The Whitehead group of the trivial group is trivial**: `ℤ[1] = ℤ`, and every class of
`K₁(ℤ) = {±1}` is that of a trivial unit. -/
instance instSubsingleton [Subsingleton G] : Subsingleton (WhiteheadGroup G) := by
  refine subsingleton_of_forall_eq 1 fun y ↦ ?_
  obtain ⟨x, rfl⟩ := mk_surjective y
  let e : MonoidAlgebra ℤ G ≃+* ℤ := MonoidAlgebra.uniqueRingEquiv G
  -- Over `ℤ`, the class of `x` is that of the `1 × 1` matrix of its determinant `u = ±1`.
  let E := AlgebraicK1.detEquiv (specialAlgebraicK1_eq_bot_of_euclideanDomain ℤ)
  obtain ⟨u, hu⟩ := E.symm.surjective (AlgebraicK1.map (e : MonoidAlgebra ℤ G →+* ℤ) x)
  rw [AlgebraicK1.detEquiv_symm_apply] at hu
  have hx : x = AlgebraicK1.map (e.symm : ℤ →+* MonoidAlgebra ℤ G) (AlgebraicK1.ofUnits ℤ u) := by
    rw [hu, AlgebraicK1.map_map]
    simp
  have hs : Units.map ((e.symm : ℤ →+* MonoidAlgebra ℤ G) : ℤ →* MonoidAlgebra ℤ G) u =
      MonoidAlgebra.unitsSingle (u, 1) := by
    ext : 1
    rw [Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe,
      MonoidAlgebra.uniqueRingEquiv_symm_apply, MonoidAlgebra.coe_unitsSingle, Units.val_one]
  rw [hx, AlgebraicK1.map_ofUnits, hs, mk_ofUnits_unitsSingle]

end WhiteheadGroup

end TauCeti
