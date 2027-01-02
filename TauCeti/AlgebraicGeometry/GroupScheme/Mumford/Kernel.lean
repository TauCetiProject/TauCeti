/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Mumford

/-!
# The kernel of the Mumford correspondence

Let `G` be a monoid scheme over `S`. This file studies the kernel of the normalized Mumford
correspondence `mumfordClass G : Pic(G) → Pic(G ×ₛ G)`: a class `c` lies in it when
`m^*c · π^*e^*c = p₁^*c · p₂^*c`. Equivalently:

* the pairing `⟨x, y⟩_c` vanishes on all pairs of `T`-points, that is,
  `(x y)^*c · 1^*c = x^*c · y^*c` for every `T` over `S`
  (`mem_ker_mumfordClass_iff_forall_pairing_eq_one`);
* the Mumford map `φ_L` is trivial
  (`mem_ker_mumfordClass_iff_forall_mumfordPicardMap_app_eq_one`). Its value at a point
  `a : T ⟶ G` is the rigidified class of
  `t_a^*L_T ⊗ L_T⁻¹ ⊗ π_T^*(e_T^*L_T ⊗ (a^*L_T)⁻¹)`; the factor pulled back from `T` makes it
  trivial along the unit. Thus the kernel of `mumfordClass G` is the kernel of `L ↦ φ_L`.

Classes pulled back from `S` lie in the kernel, and the kernel is stable under pullback along
homomorphisms and under base change. When the cube class of `L` is trivial, every value `φ_L(a)`
at a point `a : T ⟶ G` lies in the kernel for the base change `G_T`
(`mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one`). For `c` in the kernel, the map
`x ↦ x^*c / 1^*c` is a homomorphism from `T`-points of `G` to `Pic(T)`
(`kerMumfordClassPointHom`). On a group scheme, taking `x = 𝟙 G` (the universal point) gives
`[n]^*c = cⁿ · π^*(e^*c)^{1 - n}` for every integer `n`
(`pullback_zpow_id_of_mem_ker_mumfordClass`). If every line bundle on `S` is trivial, this gives
`[-1]^*c = c⁻¹` (`pullback_inv_left_of_mem_ker_mumfordClass`).

The quotient `MumfordQuotient G = Pic(G) / ker (mumfordClass G)` carries an injective homomorphism
`MumfordQuotient.toMumfordClass` into `Pic(G ×ₛ G)`, so two classes have the same image in it
exactly when they have the same Mumford class. It is contravariant in homomorphisms of monoid
schemes (`MumfordQuotient.pullback`) and receives a base-change map (`MumfordQuotient.baseChange`).

For an arbitrary monoid scheme the kernel need not be the subgroup of algebraically trivial classes.
For instance, on `E × ℤ/2` with `E` an elliptic curve over an algebraically closed field, a class
`(L₀, L₁)` with `L₀, L₁ ∈ Pic⁰(E)` is algebraically trivial, but it lies in the kernel only when
`L₀ ≅ L₁`. For an abelian variety `A` the kernel is the classical `Pic⁰(A)` and the quotient is the
Néron–Severi group (Mumford, §8; Milne, Corollary 12.8); this specialization is
`TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri`.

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

/-! ### Characterizations of the kernel -/

section Monoid

variable {G : Over S} [MonObj G]

/-- A class lies in the kernel of `mumfordClass G` exactly when its pairing vanishes on all pairs
of `T`-points: for every `T` over `S` and all `x y : T ⟶ G`,
`(x y)^*c · (x^*c)⁻¹ · (y^*c)⁻¹ · 1^*c = 1`. -/
theorem mem_ker_mumfordClass_iff_forall_pairing_eq_one {c : LineBundleClass G.left} :
    c ∈ (mumfordClass G).ker ↔ ∀ (T : Over S) (x y : T ⟶ G), LineBundleClass.pairing c x y = 1 := by
  rw [MonoidHom.mem_ker, mumfordClass_eq_pairing]
  refine ⟨fun h T x y ↦ ?_, fun h ↦ h _ _ _⟩
  -- Every pair of points factors through the universal pair of projections.
  simpa only [LineBundleClass.pullback_pairing, lift_fst, lift_snd, h,
    LineBundleClass.pullback_one] using
      (LineBundleClass.pullback_pairing c (lift x y) (fst G G) (snd G G)).symm

/-- For a class `c` in the kernel of `mumfordClass G`, `(x y)^*c · 1^*c = x^*c · y^*c` for all
`T`-points `x` and `y`. -/
theorem pullback_mul_mul_pullback_one_of_mem_ker_mumfordClass {c : LineBundleClass G.left}
    (hc : c ∈ (mumfordClass G).ker) {T : Over S} (x y : T ⟶ G) :
    LineBundleClass.pullback (x * y).left c * LineBundleClass.pullback (1 : T ⟶ G).left c =
      LineBundleClass.pullback x.left c * LineBundleClass.pullback y.left c := by
  have h := mem_ker_mumfordClass_iff_forall_pairing_eq_one.mp hc T x y
  rw [LineBundleClass.pairing_def] at h
  rw [← div_eq_one, ← h]
  simp only [div_eq_mul_inv, mul_inv]
  ac_rfl

/-- When every line bundle on the base is trivial, for instance over a field or a local ring, a
class `c` lies in the kernel of `mumfordClass G` exactly when `m^*c = p₁^*c · p₂^*c` on `G ×ₛ G`. -/
theorem mem_ker_mumfordClass_iff_of_subsingleton [Subsingleton (LineBundleClass S)]
    {c : LineBundleClass G.left} :
    c ∈ (mumfordClass G).ker ↔ LineBundleClass.pullback μ[G].left c =
      LineBundleClass.pullback (fst G G).left c * LineBundleClass.pullback (snd G G).left c := by
  -- The unit object of `Over S` has underlying scheme `S`.
  have : Subsingleton (LineBundleClass (𝟙_ (Over S)).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass S))
  have h : LineBundleClass.pullback (toUnit (G ⊗ G) ≫ η[G]).left c = 1 := by
    rw [Over.comp_left, ← LineBundleClass.pullback_comp, Subsingleton.elim
      (LineBundleClass.pullback η[G].left c) 1, LineBundleClass.pullback_one]
  rw [MonoidHom.mem_ker, mumfordClass_apply, h, _root_.mul_one, div_eq_one]

/-- Classes pulled back from the base lie in the kernel of `mumfordClass G`. -/
theorem pullback_hom_mem_ker_mumfordClass (N : LineBundleClass S) :
    LineBundleClass.pullback G.hom N ∈ (mumfordClass G).ker :=
  MonoidHom.mem_ker.mpr (mumfordClass_pullback_hom G N)

/-- Pullback along a homomorphism of monoid schemes carries the kernel of the Mumford
correspondence into the kernel of the Mumford correspondence. -/
theorem pullback_mem_ker_mumfordClass {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f]
    {c : LineBundleClass H.left} (hc : c ∈ (mumfordClass H).ker) :
    LineBundleClass.pullback f.left c ∈ (mumfordClass G).ker := by
  rw [MonoidHom.mem_ker, ← pullback_mumfordClass, MonoidHom.mem_ker.mp hc,
    LineBundleClass.pullback_one]

/-- The kernel of `mumfordClass H` pulls back into the kernel of `mumfordClass G` along a
homomorphism `f : G ⟶ H`. -/
theorem ker_mumfordClass_le_comap {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f] :
    (mumfordClass H).ker ≤ (mumfordClass G).ker.comap (LineBundleClass.pullbackHom f.left) :=
  fun _ hc ↦ (Subgroup.mem_comap.mpr <| by
    rw [LineBundleClass.pullbackHom_apply]
    exact pullback_mem_ker_mumfordClass f hc)

/-- **The kernel of `mumfordClass G` is the kernel of the Mumford map.** The class of `L` lies in
the kernel exactly when the Mumford map `φ_L` takes every point `a : T ⟶ G` to the trivial
rigidified class, that is, when `t_a^*L_T ⊗ L_T⁻¹ ⊗ π_T^*(e_T^*L_T ⊗ (a^*L_T)⁻¹)` is trivial for
every `a`. -/
theorem mem_ker_mumfordClass_iff_forall_mumfordPicardMap_app_eq_one (L : InvertibleSheaf G.left) :
    LineBundleClass.mk L ∈ (mumfordClass G).ker ↔ ∀ (T : Over S) (a : T ⟶ G),
      ((mumfordPicardMap L).app (op T) ⟨a⟩ : RigidifiedLineBundleClass
        (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) =
        (1 : RigidifiedLineBundleClass
          (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun h T a ↦ ?_, fun h ↦ ?_⟩
  · -- Forgetting the rigidification is injective, as the base-changed unit is a section.
    apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
      (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)
    rw [toLineBundleClass_mumfordPicardMap_app_eq_pullback, h, LineBundleClass.pullback_one,
      RigidifiedLineBundleClass.toLineBundleClass_one]
  · -- Evaluate at the universal point `𝟙 G`, where the family is the Mumford bundle itself.
    have h₁ := congrArg RigidifiedLineBundleClass.toLineBundleClass (h G (𝟙 G))
    rwa [toLineBundleClass_mumfordPicardMap_app_eq_pullback, id_whiskerRight, Over.id_left,
      LineBundleClass.pullback_id, RigidifiedLineBundleClass.toLineBundleClass_one] at h₁

section BaseChange

variable {S' : Scheme.{u}} (g : S' ⟶ S)

attribute [local instance] baseChangeMonObj

/-- The kernel of the Mumford correspondence is stable under base change: if `c` lies in the
kernel of `mumfordClass G`, its pullback to the base change `G ×ₛ S'` lies in the kernel of the
Mumford correspondence of that monoid scheme over `S'`. -/
theorem pullback_snd_mem_ker_mumfordClass {c : LineBundleClass G.left}
    (hc : c ∈ (mumfordClass G).ker) :
    LineBundleClass.pullback (pullback.snd g G.hom) c ∈
      (mumfordClass (Over.mk (pullback.fst g G.hom))).ker := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  rw [LineBundleClass.pullback_mk, mem_ker_mumfordClass_iff_forall_mumfordPicardMap_app_eq_one]
  intro T a
  have hb := mumfordPicardMap_app_baseChange g L a
  rw [(mem_ker_mumfordClass_iff_forall_mumfordPicardMap_app_eq_one L).mp hc] at hb
  -- The base-change comparison of rigidified Picard functors is injective on each test object.
  let e := (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
    (η[G].w.trans Over.tensorUnit_hom)).app (op T)
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  exact hb.trans (map_one e.hom.hom).symm

/-- The kernel of `mumfordClass G` pulls back into the kernel of the Mumford correspondence of
the base change `G ×ₛ S'`. -/
theorem ker_mumfordClass_le_comap_pullback_snd :
    (mumfordClass G).ker ≤ (mumfordClass (Over.mk (pullback.fst g G.hom))).ker.comap
      (LineBundleClass.pullbackHom (pullback.snd g G.hom)) :=
  fun _ hc ↦ (Subgroup.mem_comap.mpr <| by
    rw [LineBundleClass.pullbackHom_apply]
    exact pullback_snd_mem_ker_mumfordClass g hc)

/-- **`φ_L(a)` is translation invariant over `T`.** If the cube class of `L` is trivial, then for
every point `a : T ⟶ G` the underlying class of `φ_L(a)` on `G_T` has trivial Mumford class on
`G_T ×_T G_T`. -/
theorem mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one
    {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a : T ⟶ G) :
    mumfordClass (Over.mk (pullback.fst T.hom G.hom))
      (RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap L).app (op T) ⟨a⟩)) = 1 := by
  rw [← MonoidHom.mem_ker]
  refine mem_ker_mumfordClass_iff_forall_pairing_eq_one.mpr fun U x y ↦ ?_
  rw [LineBundleClass.pairing_def]
  simp only [pullback_left_toLineBundleClass_mumfordPicardMap_app,
    Over.homEquivPullbackLeft_mul, Over.homEquivPullbackLeft_one,
    LineBundleClass.pairing_mul_right_of_cubeClass_eq_one hc,
    LineBundleClass.pairing_one_right, mul_inv_cancel_comm, mul_inv_cancel]
  exact mul_one _

end BaseChange

/-! ### Points of a class in the kernel -/

/-- For a class `c` in the kernel of `mumfordClass G`, the map `x ↦ x^*c / 1^*c` from `T`-points
of `G` to `Pic(T)`. It is a homomorphism of monoids because the pairing of `c` vanishes. -/
def kerMumfordClassPointHom (c : (mumfordClass G).ker) (T : Over S) :
    (T ⟶ G) →* LineBundleClass T.left where
  toFun x := LineBundleClass.pullback x.left c / LineBundleClass.pullback (1 : T ⟶ G).left c
  map_one' := div_self' _
  map_mul' x y := by
    rw [div_mul_div_comm, div_eq_div_iff_mul_eq_mul,
      ← pullback_mul_mul_pullback_one_of_mem_ker_mumfordClass c.property x y]
    ac_rfl

/-- `kerMumfordClassPointHom c T x` is `x^*c / 1^*c`. -/
@[simp]
theorem kerMumfordClassPointHom_apply (c : (mumfordClass G).ker) {T : Over S} (x : T ⟶ G) :
    kerMumfordClassPointHom c T x =
      LineBundleClass.pullback x.left c / LineBundleClass.pullback (1 : T ⟶ G).left c :=
  (rfl)

end Monoid

/-- For a class `c` in the kernel of the Mumford correspondence of a group scheme and a `T`-point
`x`,
`(xⁿ)^*c = (x^*c)ⁿ · (1^*c)^{1 - n}` for every integer `n`. -/
theorem pullback_zpow_of_mem_ker_mumfordClass {G : Over S} [GrpObj G]
    {c : LineBundleClass G.left}
    (hc : c ∈ (mumfordClass G).ker) {T : Over S} (x : T ⟶ G) (n : ℤ) :
    LineBundleClass.pullback (x ^ n).left c =
      LineBundleClass.pullback x.left c ^ n *
        LineBundleClass.pullback (1 : T ⟶ G).left c ^ (1 - n) := by
  have h := map_zpow (kerMumfordClassPointHom ⟨c, hc⟩ T) x n
  simp only [kerMumfordClassPointHom_apply, div_zpow] at h
  rw [div_eq_iff_eq_mul] at h
  rw [h, zpow_sub, zpow_one, div_mul_eq_mul_div, mul_div_assoc, div_eq_mul_inv]

/-- For a class `c` in the kernel of the Mumford correspondence of a group scheme, multiplication
by an integer `n` pulls `c` back
to `cⁿ · π^*(e^*c)^{1 - n}`. In particular `[-1]^*c = c⁻¹ · π^*(e^*c)²`. -/
theorem pullback_zpow_id_of_mem_ker_mumfordClass {G : Over S} [GrpObj G]
    {c : LineBundleClass G.left}
    (hc : c ∈ (mumfordClass G).ker) (n : ℤ) :
    LineBundleClass.pullback (𝟙 G ^ n).left c =
      c ^ n * LineBundleClass.pullback G.hom (LineBundleClass.pullback η[G].left c) ^ (1 - n) := by
  rw [pullback_zpow_of_mem_ker_mumfordClass hc, Over.id_left, LineBundleClass.pullback_id,
    Hom.one_def, Over.comp_left, Over.toUnit_left, LineBundleClass.pullback_comp]

/-- **Classes in the kernel of the Mumford correspondence are antisymmetric** if every line bundle
on the base `S` is trivial, for example if `S` is the spectrum of a field: `[-1]^*c = c⁻¹`. -/
theorem pullback_inv_left_of_mem_ker_mumfordClass [Subsingleton (LineBundleClass S)] {G : Over S}
    [GrpObj G] {c : LineBundleClass G.left} (hc : c ∈ (mumfordClass G).ker) :
    LineBundleClass.pullback ι[G].left c = c⁻¹ := by
  -- The unit object of `Over S` has underlying scheme `S`.
  have : Subsingleton (LineBundleClass (𝟙_ (Over S)).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass S))
  have h := pullback_zpow_id_of_mem_ker_mumfordClass hc (-1)
  rwa [zpow_neg_one, ← GrpObj.inv_eq_inv, Subsingleton.elim
    (LineBundleClass.pullback η[G].left c) 1, LineBundleClass.pullback_one, one_zpow,
    _root_.mul_one, zpow_neg_one] at h

/-! ### The quotient by the kernel -/

/-- The quotient `Pic(G) / ker (mumfordClass G)` of the Picard group of a monoid scheme `G` by the
kernel of the normalized Mumford correspondence. For an abelian variety it is the Néron–Severi
group; for a general monoid scheme it can differ from the quotient by algebraic equivalence. -/
def MumfordQuotient (G : Over S) [MonObj G] : Type (u + 1) :=
  LineBundleClass G.left ⧸ (mumfordClass G).ker

instance (G : Over S) [MonObj G] : CommGroup (MumfordQuotient G) :=
  inferInstanceAs (CommGroup (LineBundleClass G.left ⧸ (mumfordClass G).ker))

namespace MumfordQuotient

variable {G : Over S} [MonObj G]

/-- The class of a line-bundle class in the quotient by the kernel of `mumfordClass G`. -/
def mk : LineBundleClass G.left →* MumfordQuotient G :=
  QuotientGroup.mk' (mumfordClass G).ker

/-- Every element of `MumfordQuotient G` is the class of a line-bundle class. -/
theorem mk_surjective : Function.Surjective (mk : LineBundleClass G.left → MumfordQuotient G) :=
  QuotientGroup.mk'_surjective _

/-- A line-bundle class has trivial class in `MumfordQuotient G` exactly when it lies in the
kernel of `mumfordClass G`. -/
@[simp]
theorem mk_eq_one_iff {c : LineBundleClass G.left} : mk c = 1 ↔ c ∈ (mumfordClass G).ker :=
  QuotientGroup.eq_one_iff c

/-- The kernel of the class map to `MumfordQuotient G` is the kernel of `mumfordClass G`. -/
@[simp]
theorem ker_mk : (mk : LineBundleClass G.left →* MumfordQuotient G).ker = (mumfordClass G).ker :=
  QuotientGroup.ker_mk' _

/-- Two line-bundle classes have the same class in `MumfordQuotient G` exactly when their quotient
lies in the kernel of `mumfordClass G`. -/
theorem mk_eq_mk_iff_div_mem {c d : LineBundleClass G.left} :
    mk c = mk d ↔ c / d ∈ (mumfordClass G).ker := by
  rw [← mk_eq_one_iff, map_div, div_eq_one]

/-- Two line-bundle classes have the same class in `MumfordQuotient G` exactly when they have the
same normalized Mumford class. -/
theorem mk_eq_mk_iff {c d : LineBundleClass G.left} :
    mk c = mk d ↔ mumfordClass G c = mumfordClass G d := by
  rw [mk_eq_mk_iff_div_mem, MonoidHom.mem_ker, map_div, div_eq_one]

/-- Classes pulled back from the base have trivial class in `MumfordQuotient G`. -/
@[simp]
theorem mk_pullback_hom (N : LineBundleClass S) : mk (LineBundleClass.pullback G.hom N) = 1 :=
  mk_eq_one_iff.mpr (pullback_hom_mem_ker_mumfordClass N)

/-- Two homomorphisms out of `MumfordQuotient G` agree once they agree on classes of
line-bundle classes. -/
@[ext]
theorem hom_ext {M : Type*} [Monoid M] {φ ψ : MumfordQuotient G →* M}
    (h : φ.comp mk = ψ.comp mk) : φ = ψ :=
  QuotientGroup.monoidHom_ext _ h

/-- A homomorphism out of `MumfordQuotient G` is injective exactly when it sends the class of a
line-bundle class `c` to `1` only if `c` has trivial Mumford class. -/
theorem injective_iff_map_mk_eq_one {M : Type*} [MulOneClass M] (φ : MumfordQuotient G →* M) :
    Function.Injective φ ↔ ∀ c, φ (mk c) = 1 → mumfordClass G c = 1 := by
  rw [injective_iff_map_eq_one]
  refine ⟨fun h c hc ↦ MonoidHom.mem_ker.mp (mk_eq_one_iff.mp (h _ hc)), fun h x hx ↦ ?_⟩
  obtain ⟨c, rfl⟩ := mk_surjective x
  exact mk_eq_one_iff.mpr (MonoidHom.mem_ker.mpr (h c hx))

/-- The universal property of `MumfordQuotient G`: a homomorphism out of `Pic(G)` whose kernel
contains the kernel of `mumfordClass G` descends to `MumfordQuotient G`. It is unique by
`hom_ext`. -/
def lift {M : Type*} [Monoid M] (φ : LineBundleClass G.left →* M)
    (hφ : (mumfordClass G).ker ≤ φ.ker) : MumfordQuotient G →* M :=
  QuotientGroup.lift _ φ hφ

/-- On the class of `c`, the descended homomorphism `lift φ hφ` takes the value `φ c`. -/
@[simp]
theorem lift_mk {M : Type*} [Monoid M] (φ : LineBundleClass G.left →* M)
    (hφ : (mumfordClass G).ker ≤ φ.ker) (c : LineBundleClass G.left) :
    lift φ hφ (mk c) = φ c :=
  (rfl)

/-- The descended homomorphism `lift φ hφ` composed with the class map is `φ`. -/
@[simp]
theorem lift_comp_mk {M : Type*} [Monoid M] (φ : LineBundleClass G.left →* M)
    (hφ : (mumfordClass G).ker ≤ φ.ker) : (lift φ hφ).comp mk = φ :=
  MonoidHom.ext (lift_mk φ hφ)

/-- The normalized Mumford correspondence on `MumfordQuotient G`, an injective homomorphism into
`Pic(G ×ₛ G)`. -/
def toMumfordClass : MumfordQuotient G →* LineBundleClass (Limits.pullback G.hom G.hom) :=
  QuotientGroup.kerLift (mumfordClass G)

/-- On the class of `c`, the Mumford correspondence of `MumfordQuotient G` is the Mumford
class of `c`. -/
@[simp]
theorem toMumfordClass_mk (c : LineBundleClass G.left) :
    toMumfordClass (mk c) = mumfordClass G c :=
  (rfl)

/-- The Mumford correspondence is injective on `MumfordQuotient G`. -/
theorem toMumfordClass_injective :
    Function.Injective (toMumfordClass : MumfordQuotient G →* _) :=
  QuotientGroup.kerLift_injective _

/-- On a commutative monoid scheme, the Mumford class of an element of `MumfordQuotient G` is
invariant under
interchanging the two factors of `G ×ₛ G`. -/
@[simp]
theorem pullback_pullbackSymmetry_hom_toMumfordClass [IsCommMonObj G] (x : MumfordQuotient G) :
    LineBundleClass.pullback (Limits.pullbackSymmetry G.hom G.hom).hom (toMumfordClass x) =
      toMumfordClass x := by
  obtain ⟨c, rfl⟩ := mk_surjective x
  exact pullback_pullbackSymmetry_hom_mumfordClass G c

/-- Pullback of classes in `MumfordQuotient` along a homomorphism of monoid schemes. -/
def pullback {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f] :
    MumfordQuotient H →* MumfordQuotient G :=
  QuotientGroup.map _ _ (LineBundleClass.pullbackHom f.left) (ker_mumfordClass_le_comap f)

/-- Pullback of classes in `MumfordQuotient` is induced by pullback of line-bundle classes. -/
@[simp]
theorem pullback_mk {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f]
    (c : LineBundleClass H.left) : pullback f (mk c) = mk (LineBundleClass.pullback f.left c) := by
  -- Both sides unfold to the quotient map of `LineBundleClass` by the kernel of `mumfordClass`.
  have h := QuotientGroup.map_mk' _ _ _ (ker_mumfordClass_le_comap f) c
  rw [LineBundleClass.pullbackHom_apply] at h
  exact h

/-- Pullback along the identity is the identity of `MumfordQuotient G`. -/
@[simp]
theorem pullback_id : pullback (𝟙 G) = MonoidHom.id (MumfordQuotient G) := by
  ext c
  simp [Over.id_left]

/-- Pullback of classes in `MumfordQuotient` is contravariantly functorial. -/
theorem pullback_comp {H K : Over S} [MonObj H] [MonObj K] (f : G ⟶ H) (g : H ⟶ K) [IsMonHom f]
    [IsMonHom g] : pullback (f ≫ g) = (pullback f).comp (pullback g) := by
  ext c
  simp [Over.comp_left]

/-- Pullback of classes in `MumfordQuotient` only depends on the morphism. Since `pullback f`
takes an `IsMonHom f` instance, `f` cannot be rewritten in place; rewrite with this lemma
instead. -/
theorem pullback_congr {H : Over S} [MonObj H] {f g : G ⟶ H} [IsMonHom f] [IsMonHom g]
    (h : f = g) : pullback f = pullback g := by
  subst h
  rfl

/-- The Mumford correspondence of `MumfordQuotient` commutes with pullback along a
homomorphism `f`, through `f × f` on the products. -/
theorem toMumfordClass_pullback {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f]
    (x : MumfordQuotient H) :
    toMumfordClass (pullback f x) =
      LineBundleClass.pullback (X := Limits.pullback G.hom G.hom)
        (Y := Limits.pullback H.hom H.hom) (f ⊗ₘ f).left (toMumfordClass x) := by
  obtain ⟨c, rfl⟩ := mk_surjective x
  simp only [pullback_mk, toMumfordClass_mk, pullback_mumfordClass]

section BaseChange

variable {S' : Scheme.{u}} (g : S' ⟶ S)

attribute [local instance] baseChangeMonObj

/-- The base-change map of `MumfordQuotient` along `g : S' ⟶ S`, induced by pullback of
line-bundle classes along the projection `G ×ₛ S' ⟶ G`. -/
def baseChange : MumfordQuotient G →* MumfordQuotient (Over.mk (pullback.fst g G.hom)) :=
  QuotientGroup.map _ _ (LineBundleClass.pullbackHom (pullback.snd g G.hom))
    (ker_mumfordClass_le_comap_pullback_snd g)

/-- The base-change map of `MumfordQuotient` is induced by pullback of line-bundle classes. -/
@[simp]
theorem baseChange_mk (c : LineBundleClass G.left) :
    baseChange g (mk c) = mk (LineBundleClass.pullback (pullback.snd g G.hom) c) := by
  -- Both sides unfold to the quotient map of `LineBundleClass` by the kernel of `mumfordClass`.
  have h := QuotientGroup.map_mk' _ _ _ (ker_mumfordClass_le_comap_pullback_snd g) c
  rw [LineBundleClass.pullbackHom_apply] at h
  exact h

end BaseChange

end MumfordQuotient

end

end TauCeti.GroupScheme
