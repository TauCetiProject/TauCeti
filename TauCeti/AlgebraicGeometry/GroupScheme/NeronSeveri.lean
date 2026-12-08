/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Mumford

/-!
# The Néron–Severi group of a monoid scheme

Let `G` be a monoid scheme over `S`, for instance an abelian scheme or an abelian variety. The
subgroup `picZero G` of `Pic(G)` is the kernel of the normalized Mumford correspondence
`mumfordClass G : Pic(G) → Pic(G ×ₛ G)`, so a class `c` lies in it when
`m^*c · π^*e^*c = p₁^*c · p₂^*c`. Equivalently:

* the pairing `⟨x, y⟩_c` vanishes on all pairs of `T`-points, that is,
  `(x y)^*c · 1^*c = x^*c · y^*c` for every `T` over `S`
  (`mem_picZero_iff_forall_pairing_eq_one`);
* the Mumford map `φ_L`, the family `a ↦ t_a^*L_T ⊗ L_T⁻¹` of rigidified classes, is trivial
  (`mem_picZero_iff_mumfordPicardMap`). Thus `picZero G` is the kernel of `L ↦ φ_L`.

Classes pulled back from `S` lie in `picZero G`, and the subgroup is stable under pullback along
homomorphisms and under base change. For `c` in `picZero G`, the map `x ↦ x^*c / 1^*c` is a
homomorphism from `T`-points of `G` to `Pic(T)` (`picZeroPointHom`). On a group scheme, taking `x`
the identity point gives `[n]^*c = cⁿ · π^*(e^*c)^{1 - n}` for every integer `n`, so such a class
is antisymmetric up to the base (`pullback_zpow_id_of_mem_picZero`).

The **Néron–Severi group** `NeronSeveri G` is the quotient `Pic(G) / picZero G`. The Mumford
correspondence induces an injective homomorphism `NeronSeveri.toMumfordClass` into `Pic(G ×ₛ G)`,
so two classes have the same image in `NeronSeveri G` exactly when they have the same Mumford
class. The group is contravariant in homomorphisms of monoid schemes (`NeronSeveri.pullback`) and
receives a base-change map (`NeronSeveri.baseChange`).

Over a field `K` every line bundle on `Spec K` is trivial, so for an abelian variety `A` the
subgroup `picZero A` consists of the classes with `m^*c = p₁^*c · p₂^*c`
(`mem_picZero_iff_of_subsingleton`). By the seesaw principle these are the classes invariant under
translation by every geometric point (Mumford, §8), so `NeronSeveri A` is the classical
Néron–Severi group `Pic(A) / Pic⁰(A)`.

## References

* D. Mumford, *Abelian Varieties*, §8, the definition of `Pic⁰` and Theorem 1 there.
* J. S. Milne, *Abelian Varieties* (2022 revision), Corollary 12.8.
* B. Conrad, *Polarizations*, the discussion of the `Pic⁰` kernel, p. 8.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

noncomputable section

variable {S : Scheme.{u}}

/-! ### The subgroup `Pic⁰` -/

/-- The subgroup `Pic⁰(G)` of `Pic(G)`: the kernel of the normalized Mumford correspondence, that
is, the classes `c` with `m^*c · π^*e^*c = p₁^*c · p₂^*c` on `G ×ₛ G`. Equivalently it is the
kernel of `L ↦ φ_L` (`mem_picZero_iff_mumfordPicardMap`). -/
def picZero (G : Over S) [MonObj G] : Subgroup (LineBundleClass G.left) :=
  (mumfordClass G).ker

section Monoid

variable {G : Over S} [MonObj G]

/-- A class lies in `Pic⁰` exactly when its normalized Mumford class is trivial. -/
theorem mem_picZero_iff {c : LineBundleClass G.left} : c ∈ picZero G ↔ mumfordClass G c = 1 :=
  MonoidHom.mem_ker

/-- A class lies in `Pic⁰` exactly when its pairing vanishes on all pairs of `T`-points: for every
`T` over `S` and all `x y : T ⟶ G`, `(x y)^*c · (x^*c)⁻¹ · (y^*c)⁻¹ · 1^*c = 1`. -/
theorem mem_picZero_iff_forall_pairing_eq_one {c : LineBundleClass G.left} :
    c ∈ picZero G ↔ ∀ (T : Over S) (x y : T ⟶ G), LineBundleClass.pairing c x y = 1 := by
  rw [mem_picZero_iff, mumfordClass_eq_pairing]
  refine ⟨fun h T x y ↦ ?_, fun h ↦ h _ _ _⟩
  -- Every pair of points factors through the universal pair of projections.
  simpa only [LineBundleClass.pullback_pairing, lift_fst, lift_snd, h,
    LineBundleClass.pullback_one] using
      (LineBundleClass.pullback_pairing c (lift x y) (fst G G) (snd G G)).symm

/-- For a class in `Pic⁰`, `(x y)^*c · 1^*c = x^*c · y^*c` for all `T`-points `x` and `y`. -/
theorem pullback_mul_mul_pullback_one_of_mem_picZero {c : LineBundleClass G.left}
    (hc : c ∈ picZero G) {T : Over S} (x y : T ⟶ G) :
    LineBundleClass.pullback (x * y).left c * LineBundleClass.pullback (1 : T ⟶ G).left c =
      LineBundleClass.pullback x.left c * LineBundleClass.pullback y.left c := by
  have h := mem_picZero_iff_forall_pairing_eq_one.mp hc T x y
  rw [LineBundleClass.pairing_def] at h
  rw [← div_eq_one, ← h]
  simp only [div_eq_mul_inv, mul_inv]
  ac_rfl

/-- When every line bundle on the base is trivial, for instance over a field or a local ring, a
class `c` lies in `Pic⁰` exactly when `m^*c = p₁^*c · p₂^*c` on `G ×ₛ G`. -/
theorem mem_picZero_iff_of_subsingleton [Subsingleton (LineBundleClass S)]
    {c : LineBundleClass G.left} :
    c ∈ picZero G ↔ LineBundleClass.pullback μ[G].left c =
      LineBundleClass.pullback (fst G G).left c * LineBundleClass.pullback (snd G G).left c := by
  -- The unit object of `Over S` has underlying scheme `S`.
  have : Subsingleton (LineBundleClass (𝟙_ (Over S)).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass S))
  have h : LineBundleClass.pullback (toUnit (G ⊗ G) ≫ η[G]).left c = 1 := by
    rw [Over.comp_left, ← LineBundleClass.pullback_comp, Subsingleton.elim
      (LineBundleClass.pullback η[G].left c) 1, LineBundleClass.pullback_one]
  rw [mem_picZero_iff, mumfordClass_apply, h, _root_.mul_one, div_eq_one]

/-- Classes pulled back from the base lie in `Pic⁰`. -/
@[simp]
theorem pullback_hom_mem_picZero (N : LineBundleClass S) :
    LineBundleClass.pullback G.hom N ∈ picZero G :=
  mem_picZero_iff.mpr (mumfordClass_pullback_hom G N)

/-- Pullback along a homomorphism of monoid schemes carries `Pic⁰` into `Pic⁰`. -/
theorem pullback_mem_picZero {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f]
    {c : LineBundleClass H.left} (hc : c ∈ picZero H) :
    LineBundleClass.pullback f.left c ∈ picZero G := by
  rw [mem_picZero_iff, ← pullback_mumfordClass, mem_picZero_iff.mp hc,
    LineBundleClass.pullback_one]

/-- `Pic⁰` of `H` pulls back into `Pic⁰` of `G` along a homomorphism `f : G ⟶ H`. -/
theorem picZero_le_comap {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f] :
    picZero H ≤ (picZero G).comap (LineBundleClass.pullbackHom f.left) :=
  fun _ hc ↦ (Subgroup.mem_comap.mpr <| by
    rw [LineBundleClass.pullbackHom_apply]
    exact pullback_mem_picZero f hc)

/-- **`Pic⁰` is the kernel of the Mumford map.** The class of `L` lies in `Pic⁰` exactly when the
Mumford map `φ_L` takes every point `a : T ⟶ G` to the trivial rigidified class, that is, when
`t_a^*L_T ⊗ L_T⁻¹`, normalized along the unit, is trivial for every `a`. -/
theorem mem_picZero_iff_mumfordPicardMap (L : InvertibleSheaf G.left) :
    LineBundleClass.mk L ∈ picZero G ↔ ∀ (T : Over S) (a : T ⟶ G),
      ((mumfordPicardMap L).app (op T) ⟨a⟩ : RigidifiedLineBundleClass
        (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) =
        (1 : RigidifiedLineBundleClass
          (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) := by
  rw [mem_picZero_iff]
  refine ⟨fun h T a ↦ ?_, fun h ↦ ?_⟩
  · -- Forgetting the rigidification is injective, as the base-changed unit is a section.
    apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
      (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)
    rw [toLineBundleClass_mumfordPicardMap_app_eq_pullback, h, LineBundleClass.pullback_one,
      RigidifiedLineBundleClass.toLineBundleClass_one]
  · -- Evaluate at the identity point of `G`, where the family is the Mumford bundle itself.
    have h₁ := congrArg RigidifiedLineBundleClass.toLineBundleClass (h G (𝟙 G))
    rwa [toLineBundleClass_mumfordPicardMap_app_eq_pullback, id_whiskerRight, Over.id_left,
      LineBundleClass.pullback_id, RigidifiedLineBundleClass.toLineBundleClass_one] at h₁

section BaseChange

variable {S' : Scheme.{u}} (g : S' ⟶ S)

attribute [local instance] baseChangeMonObj

/-- `Pic⁰` is stable under base change: if `c` lies in `Pic⁰` of `G`, its pullback to the base
change `G ×ₛ S'` lies in `Pic⁰` of that monoid scheme over `S'`. -/
theorem pullback_snd_mem_picZero {c : LineBundleClass G.left} (hc : c ∈ picZero G) :
    LineBundleClass.pullback (pullback.snd g G.hom) c ∈
      picZero (Over.mk (pullback.fst g G.hom)) := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  rw [LineBundleClass.pullback_mk, mem_picZero_iff_mumfordPicardMap]
  intro T a
  have hb := mumfordPicardMap_app_baseChange g L a
  rw [(mem_picZero_iff_mumfordPicardMap L).mp hc] at hb
  -- The base-change comparison of rigidified Picard functors is injective on each test object.
  let e := (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
    (η[G].w.trans Over.tensorUnit_hom)).app (op T)
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  exact hb.trans (map_one e.hom.hom).symm

/-- `Pic⁰` of `G` pulls back into `Pic⁰` of the base change `G ×ₛ S'`. -/
theorem picZero_le_comap_pullback_snd :
    picZero G ≤ (picZero (Over.mk (pullback.fst g G.hom))).comap
      (LineBundleClass.pullbackHom (pullback.snd g G.hom)) :=
  fun _ hc ↦ (Subgroup.mem_comap.mpr <| by
    rw [LineBundleClass.pullbackHom_apply]
    exact pullback_snd_mem_picZero g hc)

end BaseChange

/-! ### Points of a class in `Pic⁰` -/

/-- For a class `c` in `Pic⁰`, the map `x ↦ x^*c / 1^*c` from `T`-points of `G` to `Pic(T)`. It is
a homomorphism of monoids by the defining identity of `Pic⁰`. -/
def picZeroPointHom (c : picZero G) (T : Over S) : (T ⟶ G) →* LineBundleClass T.left where
  toFun x := LineBundleClass.pullback x.left c / LineBundleClass.pullback (1 : T ⟶ G).left c
  map_one' := div_self' _
  map_mul' x y := by
    rw [div_mul_div_comm, div_eq_div_iff_mul_eq_mul,
      ← pullback_mul_mul_pullback_one_of_mem_picZero c.property x y]
    ac_rfl

/-- `picZeroPointHom c T x` is `x^*c / 1^*c`. -/
@[simp]
theorem picZeroPointHom_apply (c : picZero G) {T : Over S} (x : T ⟶ G) :
    picZeroPointHom c T x =
      LineBundleClass.pullback x.left c / LineBundleClass.pullback (1 : T ⟶ G).left c :=
  (rfl)

end Monoid

/-- For a class `c` in `Pic⁰` of a group scheme and a `T`-point `x`,
`(xⁿ)^*c = (x^*c)ⁿ · (1^*c)^{1 - n}` for every integer `n`. -/
theorem pullback_zpow_of_mem_picZero {G : Over S} [GrpObj G] {c : LineBundleClass G.left}
    (hc : c ∈ picZero G) {T : Over S} (x : T ⟶ G) (n : ℤ) :
    LineBundleClass.pullback (x ^ n).left c =
      LineBundleClass.pullback x.left c ^ n *
        LineBundleClass.pullback (1 : T ⟶ G).left c ^ (1 - n) := by
  have h := map_zpow (picZeroPointHom ⟨c, hc⟩ T) x n
  simp only [picZeroPointHom_apply, div_zpow] at h
  rw [div_eq_iff_eq_mul] at h
  rw [h, zpow_sub, zpow_one, div_mul_eq_mul_div, mul_div_assoc, div_eq_mul_inv]

/-- For a class `c` in `Pic⁰` of a group scheme, multiplication by an integer `n` pulls `c` back
to `cⁿ · π^*(e^*c)^{1 - n}`. In particular `[-1]^*c = c⁻¹ · π^*(e^*c)²`. -/
theorem pullback_zpow_id_of_mem_picZero {G : Over S} [GrpObj G] {c : LineBundleClass G.left}
    (hc : c ∈ picZero G) (n : ℤ) :
    LineBundleClass.pullback (𝟙 G ^ n).left c =
      c ^ n * LineBundleClass.pullback G.hom (LineBundleClass.pullback η[G].left c) ^ (1 - n) := by
  rw [pullback_zpow_of_mem_picZero hc, Over.id_left, LineBundleClass.pullback_id, Hom.one_def,
    Over.comp_left, Over.toUnit_left, LineBundleClass.pullback_comp]

/-! ### The Néron–Severi group -/

/-- The **Néron–Severi group** of a monoid scheme `G`: the quotient `Pic(G) / Pic⁰(G)` of the
Picard group by the kernel of the Mumford correspondence. -/
def NeronSeveri (G : Over S) [MonObj G] : Type (u + 1) :=
  LineBundleClass G.left ⧸ picZero G

instance (G : Over S) [MonObj G] : CommGroup (NeronSeveri G) :=
  inferInstanceAs (CommGroup (LineBundleClass G.left ⧸ picZero G))

namespace NeronSeveri

variable {G : Over S} [MonObj G]

/-- The class in the Néron–Severi group of a line-bundle class. -/
def mk : LineBundleClass G.left →* NeronSeveri G :=
  QuotientGroup.mk' (picZero G)

/-- Every element of the Néron–Severi group is the class of a line-bundle class. -/
theorem mk_surjective : Function.Surjective (mk : LineBundleClass G.left → NeronSeveri G) :=
  QuotientGroup.mk'_surjective _

/-- A line-bundle class has trivial Néron–Severi class exactly when it lies in `Pic⁰`. -/
@[simp]
theorem mk_eq_one_iff {c : LineBundleClass G.left} : mk c = 1 ↔ c ∈ picZero G :=
  QuotientGroup.eq_one_iff c

/-- The kernel of the class map to the Néron–Severi group is `Pic⁰`. -/
@[simp]
theorem ker_mk : (mk : LineBundleClass G.left →* NeronSeveri G).ker = picZero G :=
  QuotientGroup.ker_mk' _

/-- Two line-bundle classes have the same Néron–Severi class exactly when their quotient lies
in `Pic⁰`. -/
theorem mk_eq_mk_iff_div_mem {c d : LineBundleClass G.left} :
    mk c = mk d ↔ c / d ∈ picZero G := by
  rw [← mk_eq_one_iff, map_div, div_eq_one]

/-- Two line-bundle classes have the same Néron–Severi class exactly when they have the same
normalized Mumford class. -/
theorem mk_eq_mk_iff {c d : LineBundleClass G.left} :
    mk c = mk d ↔ mumfordClass G c = mumfordClass G d := by
  rw [mk_eq_mk_iff_div_mem, mem_picZero_iff, map_div, div_eq_one]

/-- Classes pulled back from the base have trivial Néron–Severi class. -/
@[simp]
theorem mk_pullback_hom (N : LineBundleClass S) : mk (LineBundleClass.pullback G.hom N) = 1 :=
  mk_eq_one_iff.mpr (pullback_hom_mem_picZero N)

/-- Two homomorphisms out of the Néron–Severi group agree once they agree on classes of
line-bundle classes. -/
@[ext]
theorem hom_ext {M : Type*} [Monoid M] {φ ψ : NeronSeveri G →* M}
    (h : φ.comp mk = ψ.comp mk) : φ = ψ :=
  QuotientGroup.monoidHom_ext _ h

/-- The normalized Mumford correspondence on the Néron–Severi group, an injective homomorphism
`NS(G) → Pic(G ×ₛ G)`. -/
def toMumfordClass : NeronSeveri G →* LineBundleClass (Limits.pullback G.hom G.hom) :=
  QuotientGroup.kerLift (mumfordClass G)

/-- On the class of `c`, the Mumford correspondence of the Néron–Severi group is the Mumford
class of `c`. -/
@[simp]
theorem toMumfordClass_mk (c : LineBundleClass G.left) :
    toMumfordClass (mk c) = mumfordClass G c :=
  (rfl)

/-- The Mumford correspondence is injective on the Néron–Severi group. -/
theorem toMumfordClass_injective :
    Function.Injective (toMumfordClass : NeronSeveri G →* _) :=
  QuotientGroup.kerLift_injective _

/-- On a commutative monoid scheme, the Mumford class of a Néron–Severi class is invariant under
interchanging the two factors of `G ×ₛ G`. -/
@[simp]
theorem pullback_pullbackSymmetry_hom_toMumfordClass [IsCommMonObj G] (x : NeronSeveri G) :
    LineBundleClass.pullback (Limits.pullbackSymmetry G.hom G.hom).hom (toMumfordClass x) =
      toMumfordClass x := by
  obtain ⟨c, rfl⟩ := mk_surjective x
  exact pullback_pullbackSymmetry_hom_mumfordClass G c

/-- Pullback of Néron–Severi classes along a homomorphism of monoid schemes. -/
def pullback {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f] :
    NeronSeveri H →* NeronSeveri G :=
  QuotientGroup.map _ _ (LineBundleClass.pullbackHom f.left) (picZero_le_comap f)

/-- Pullback of Néron–Severi classes is induced by pullback of line-bundle classes. -/
@[simp]
theorem pullback_mk {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f]
    (c : LineBundleClass H.left) : pullback f (mk c) = mk (LineBundleClass.pullback f.left c) := by
  -- Both sides unfold to the quotient map of `LineBundleClass` by `picZero`.
  have h := QuotientGroup.map_mk' _ _ _ (picZero_le_comap f) c
  rw [LineBundleClass.pullbackHom_apply] at h
  exact h

/-- Pullback along the identity is the identity of the Néron–Severi group. -/
@[simp]
theorem pullback_id : pullback (𝟙 G) = MonoidHom.id (NeronSeveri G) := by
  ext c
  simp [Over.id_left]

/-- Pullback of Néron–Severi classes is contravariantly functorial. -/
theorem pullback_comp {H K : Over S} [MonObj H] [MonObj K] (f : G ⟶ H) (g : H ⟶ K) [IsMonHom f]
    [IsMonHom g] : pullback (f ≫ g) = (pullback f).comp (pullback g) := by
  ext c
  simp [Over.comp_left]

/-- The Mumford correspondence of the Néron–Severi group commutes with pullback along a
homomorphism `f`, through `f × f` on the products. -/
theorem toMumfordClass_pullback {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f]
    (x : NeronSeveri H) :
    toMumfordClass (pullback f x) =
      LineBundleClass.pullback (X := Limits.pullback G.hom G.hom)
        (Y := Limits.pullback H.hom H.hom) (f ⊗ₘ f).left (toMumfordClass x) := by
  obtain ⟨c, rfl⟩ := mk_surjective x
  simp only [pullback_mk, toMumfordClass_mk, pullback_mumfordClass]

section BaseChange

variable {S' : Scheme.{u}} (g : S' ⟶ S)

attribute [local instance] baseChangeMonObj

/-- The base-change map of Néron–Severi groups along `g : S' ⟶ S`, induced by pullback of
line-bundle classes along the projection `G ×ₛ S' ⟶ G`. -/
def baseChange : NeronSeveri G →* NeronSeveri (Over.mk (pullback.fst g G.hom)) :=
  QuotientGroup.map _ _ (LineBundleClass.pullbackHom (pullback.snd g G.hom))
    (picZero_le_comap_pullback_snd g)

/-- The base-change map of Néron–Severi groups is induced by pullback of line-bundle classes. -/
@[simp]
theorem baseChange_mk (c : LineBundleClass G.left) :
    baseChange g (mk c) = mk (LineBundleClass.pullback (pullback.snd g G.hom) c) := by
  -- Both sides unfold to the quotient map of `LineBundleClass` by `picZero`.
  have h := QuotientGroup.map_mk' _ _ _ (picZero_le_comap_pullback_snd g) c
  rw [LineBundleClass.pullbackHom_apply] at h
  exact h

end BaseChange

end NeronSeveri

end

end TauCeti.GroupScheme
