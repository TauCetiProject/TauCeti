/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Pullback.Points

/-!
# The kernel of the pairing of a line bundle class on a group scheme

Let `G` be a group object of `Over S`, for instance a group scheme over `S`, and `c` a class of
line bundles on `G`, with pairing `⟨x, y⟩_c` (`LineBundleClass.pairing`). For `T` over `S`, a
`T`-point `a` of `G` gives the point `a ∘ pr₁` of `G` over `T ×_S G`, and `pr₂` is the
tautological point of `G` there. The `T`-points `a` with `⟨a ∘ pr₁, pr₂⟩_c = 1` on `T ×_S G` form
a subgroup `K(c)(T)` of the `T`-points of `G`, the *kernel of the pairing* of `c`
(`LineBundleClass.pairingKernel c T`). Its members are the `T`-points that pair trivially with
every point of `G` over every `T`-scheme, so these subgroups are stable under pullback along every
morphism of test schemes. No theorem of the cube is needed for them to be subgroups: the cocycle
identity of the pairing suffices.

The pairing `⟨a ∘ pr₁, pr₂⟩_c` is the class `t_a^*c · c⁻¹` on `T ×_S G`, corrected by classes
pulled back from `T`, where `t_a` is the translation by `a`. So `a` lies in `K(c)(T)` exactly when
`t_a^*c` is `c` up to a class pulled back from `T`, and exactly when `t_a^*c = c` if the Picard
group of `T` is trivial. For a line bundle `L` on `G` with class `c`, the subgroups `K(c)(T)` are
the kernels of the Mumford family `φ_L` from the points of `G` to its rigidified Picard functor
(`TauCeti.GroupScheme.mumfordPicardMap_app_eq_one_iff`). For an abelian scheme they are the
`T`-points of the kernel `K(L)` of the homomorphism `φ_L` to the dual. For `G` proper and flat with
geometrically integral fibres over a locally Noetherian scheme `S`, this group functor is
represented by a closed subgroup scheme of `G`; this is proved in
`TauCeti.AlgebraicGeometry.GroupScheme.Mumford.ClosedSubgroup`.

## Main definitions

* `TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernel c T`: the subgroup of the `T`-points
  `a` of `G` with `⟨a ∘ pr₁, pr₂⟩_c = 1` on `T ×_S G`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.mem_pairingKernel_iff_forall`: a `T`-point is in the
  kernel exactly when its pullback along every `g : T' ⟶ T` pairs trivially with every `T'`-point.
* `TauCeti.AlgebraicGeometry.LineBundleClass.comp_mem_pairingKernel`: the kernels are stable
  under pullback of test schemes.
* `TauCeti.AlgebraicGeometry.LineBundleClass.pairing_comp_mul_of_mem_pairingKernel`: translating
  the first argument of the pairing by a point of the kernel does not change the pairing.
* `TauCeti.AlgebraicGeometry.LineBundleClass.mem_pairingKernel_iff_exists_pullback_mul` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.mem_pairingKernel_iff_of_subsingleton`: the kernel
  consists of the points whose translation fixes `c` up to a class from the test scheme.
* `TauCeti.AlgebraicGeometry.LineBundleClass.zpow_mem_pairingKernel_iff_of_cubeClass_eq_one` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.mem_pairingKernel_zpow_of_zpow_eq_one`: when the cube
  class of `c` is trivial, `aⁿ ∈ K(c)` exactly when `a ∈ K(cⁿ)`, and so the `n`-torsion points lie
  in `K(cⁿ)`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.mem_pairingKernel_pullback_fst_iff`: the formation
  of the kernel commutes with arbitrary base change of `G`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.sectionsMulEquivPoints_mem_pairingKernel_iff`: the
  kernel on `T`-points, in terms of the sections of `G ×_S T` over `T`.

## References

* D. Mumford, *Abelian Varieties*, §6 (the definition of `K(L)` following the theorem of the
  square) and §13 (`K(L)` as a closed subgroup scheme).
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1 and the
  introduction to §5.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {S : AlgebraicGeometry.Scheme.{u}} {G : Over S}

section Group

variable [GrpObj G] {c : LineBundleClass G.left} {T : Over S}

/-- Pulling the identity `⟨a ∘ pr₁, pr₂⟩_c = 1` back along `(g, y) : T' ⟶ T ×_S G` shows that
`g ≫ a` pairs trivially with `y`. -/
private lemma pairing_comp_eq_one_of_pairing_fst_snd_eq_one {a : T ⟶ G}
    (ha : pairing c (fst T G ≫ a) (snd T G) = 1) {T' : Over S} (g : T' ⟶ T) (y : T' ⟶ G) :
    pairing c (g ≫ a) y = 1 := by
  have h := congrArg (pullback (CartesianMonoidalCategory.lift g y).left) ha
  rwa [pullback_pairing, lift_fst_assoc, lift_snd, pullback_one] at h

variable (c T) in
/-- The **kernel of the pairing** of a line bundle class `c` on a group object `G` of `Over S`,
at a test object `T`: the subgroup of the `T`-points `a` of `G` with `⟨a ∘ pr₁, pr₂⟩_c = 1` on
`T ×_S G`. Its members pair trivially with every point over every `T`-scheme
(`LineBundleClass.mem_pairingKernel_iff_forall`). For the class of a line bundle `L` this is the
kernel at `T` of the Mumford family `φ_L`, the group `K(L)(T)`. -/
def pairingKernel : Subgroup (T ⟶ G) where
  carrier := {a | pairing c (fst T G ≫ a) (snd T G) = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    -- The cocycle identity for `a ∘ pr₁`, `b ∘ pr₁` and `pr₂`, whose terms pairing `a` are trivial.
    have h := pairing_mul_pairing_assoc c (fst T G ≫ a) (fst T G ≫ b) (snd T G)
    rwa [pairing_comp_eq_one_of_pairing_fst_snd_eq_one ha,
      pairing_comp_eq_one_of_pairing_fst_snd_eq_one ha, hb, _root_.one_mul, _root_.mul_one,
      ← MonObj.comp_mul] at h
  inv_mem' {a} ha := by
    -- The cocycle identity for `a ∘ pr₁`, `a⁻¹ ∘ pr₁` and `pr₂`.
    have h := pairing_mul_pairing_assoc c (fst T G ≫ a) (fst T G ≫ a⁻¹) (snd T G)
    rw [pairing_comp_eq_one_of_pairing_fst_snd_eq_one ha,
      pairing_comp_eq_one_of_pairing_fst_snd_eq_one ha, ← MonObj.comp_mul, mul_inv_cancel,
      MonObj.comp_one, pairing_one_left] at h
    simpa only [Set.mem_ofPred_eq, _root_.one_mul] using h.symm

/-- A `T`-point `a` is in the kernel of the pairing of `c` exactly when `⟨a ∘ pr₁, pr₂⟩_c = 1`
on `T ×_S G`. -/
@[simp]
lemma mem_pairingKernel_iff {a : T ⟶ G} :
    a ∈ pairingKernel c T ↔ pairing c (fst T G ≫ a) (snd T G) = 1 :=
  Iff.rfl

/-- A `T`-point `a` is in the kernel of the pairing of `c` exactly when, for every `g : T' ⟶ T`,
the point `g ≫ a` pairs trivially with every `T'`-point. -/
lemma mem_pairingKernel_iff_forall {a : T ⟶ G} :
    a ∈ pairingKernel c T ↔
      ∀ ⦃T' : Over S⦄ (g : T' ⟶ T) (y : T' ⟶ G), pairing c (g ≫ a) y = 1 :=
  ⟨fun ha _ ↦ pairing_comp_eq_one_of_pairing_fst_snd_eq_one ha, fun h ↦ h (fst T G) (snd T G)⟩

/-- The kernels of the pairing are stable under pullback of test objects. -/
lemma comp_mem_pairingKernel {a : T ⟶ G} (ha : a ∈ pairingKernel c T) {T' : Over S}
    (g : T' ⟶ T) : g ≫ a ∈ pairingKernel c T' :=
  mem_pairingKernel_iff_forall.mpr fun _ g' y ↦ by
    simpa only [Category.assoc] using mem_pairingKernel_iff_forall.mp ha (g' ≫ g) y

/-- Translating the first argument of the pairing by a point of the kernel does not change the
pairing: `⟨(g ≫ a) x, y⟩_c = ⟨x, y⟩_c`. -/
lemma pairing_comp_mul_of_mem_pairingKernel {a : T ⟶ G} (ha : a ∈ pairingKernel c T)
    {T' : Over S} (g : T' ⟶ T) (x y : T' ⟶ G) :
    pairing c ((g ≫ a) * x) y = pairing c x y := by
  have h := pairing_mul_pairing_assoc c (g ≫ a) x y
  rwa [mem_pairingKernel_iff_forall.mp ha, mem_pairingKernel_iff_forall.mp ha, _root_.one_mul,
    _root_.one_mul] at h

/-- For an `S`-point `z`, membership in the kernel of the pairing is the single identity
`⟨z, id⟩_c = 1` on `G`, where `z` stands for the constant point `G ⟶ S ⟶ G`. -/
lemma mem_pairingKernel_tensorUnit_iff {z : 𝟙_ (Over S) ⟶ G} :
    z ∈ pairingKernel c (𝟙_ (Over S)) ↔ pairing c (toUnit G ≫ z) (𝟙 G) = 1 := by
  refine ⟨fun hz ↦ mem_pairingKernel_iff_forall.mp hz (toUnit G) (𝟙 G), fun hz ↦ ?_⟩
  refine mem_pairingKernel_iff_forall.mpr fun T' g y ↦ ?_
  rw [toUnit_unique g (toUnit T')]
  simpa using congrArg (pullback y.left) hz

/-- Every point is in the kernel of the pairing of the trivial class. -/
@[simp]
lemma pairingKernel_one (T : Over S) : pairingKernel (1 : LineBundleClass G.left) T = ⊤ := by
  ext
  simp

/-- A class and its inverse have the same kernel of the pairing. -/
@[simp]
lemma pairingKernel_inv (c : LineBundleClass G.left) (T : Over S) :
    pairingKernel c⁻¹ T = pairingKernel c T := by
  ext
  simp

/-- A point in the kernels of the pairings of `c` and of `d` is in the kernel of the pairing of
`c * d`. -/
lemma inf_le_pairingKernel_mul (c d : LineBundleClass G.left) (T : Over S) :
    pairingKernel c T ⊓ pairingKernel d T ≤ pairingKernel (c * d) T := by
  intro a ha
  simp_all [Subgroup.mem_inf, pairing_mul]

/-- The kernel of the pairing of `c` is contained in that of every power of `c`. -/
lemma pairingKernel_le_pairingKernel_zpow (c : LineBundleClass G.left) (T : Over S) (n : ℤ) :
    pairingKernel c T ≤ pairingKernel (c ^ n) T := by
  intro a ha
  rw [mem_pairingKernel_iff, pairing_zpow, (mem_pairingKernel_iff).mp ha, one_zpow]

/-- Every point is in the kernel of the pairing of a class pulled back from the base. -/
@[simp]
lemma pairingKernel_pullback_hom (d : LineBundleClass S) (T : Over S) :
    pairingKernel (pullback G.hom d) T = ⊤ := by
  ext
  simp

/-- Tensoring with a class pulled back from the base does not change the kernel of the
pairing. -/
@[simp]
lemma pairingKernel_mul_pullback_hom (c : LineBundleClass G.left) (d : LineBundleClass S)
    (T : Over S) : pairingKernel (c * pullback G.hom d) T = pairingKernel c T := by
  ext
  simp

/-- **Translations by points of the kernel.** A `T`-point `a` is in the kernel of the pairing of
`c` exactly when the translation `(t, x) ↦ (t, a(t) x)` of `T ×_S G` pulls `c` back to `c` up to
a class pulled back from `T`: `(a ∘ pr₁ · pr₂)^*c = pr₂^*c · pr₁^*d` for some class `d` on `T`. -/
lemma mem_pairingKernel_iff_exists_pullback_mul {a : T ⟶ G} :
    a ∈ pairingKernel c T ↔ ∃ d : LineBundleClass T.left,
      pullback ((fst T G ≫ a) * snd T G).left c =
        pullback (snd T G).left c * pullback (fst T G).left d := by
  have hfst (b : T ⟶ G) :
      pullback (fst T G ≫ b).left c = pullback (fst T G).left (pullback b.left c) := by
    rw [Over.comp_left, pullback_comp]
  have hone : pullback (1 : T ⊗ G ⟶ G).left c =
      pullback (fst T G).left (pullback (1 : T ⟶ G).left c) := by
    rw [← hfst, MonObj.comp_one]
  rw [mem_pairingKernel_iff]
  constructor
  · intro h
    refine ⟨pullback a.left c / pullback (1 : T ⟶ G).left c, ?_⟩
    rw [← div_eq_one, ← h, pairing_def, hfst, hone, pullback_div]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_div]
    abel
  · rintro ⟨d, hd⟩
    -- The pairing is the pullback along `pr₁` of a class `e` on `T`; restricting along the unit
    -- section `t ↦ (t, 1)` shows `e = ⟨a, 1⟩_c = 1`.
    have hpair : pairing c (fst T G ≫ a) (snd T G) = pullback (fst T G).left
        (d * (pullback a.left c)⁻¹ * pullback (1 : T ⟶ G).left c) := by
      rw [pairing_def, hfst, hone, hd]
      simp only [pullback_mul, pullback_inv]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    have he : d * (pullback a.left c)⁻¹ * pullback (1 : T ⟶ G).left c = 1 := by
      have h := congrArg (pullback (CartesianMonoidalCategory.lift (𝟙 T) (1 : T ⟶ G)).left) hpair
      rwa [pullback_pairing, lift_fst_assoc, Category.id_comp, lift_snd, pairing_one_right,
        pullback_comp, ← Over.comp_left, lift_fst, Over.id_left, pullback_id, eq_comm] at h
    rw [hpair, he, pullback_one]

/-- When the Picard group of `T` is trivial, a `T`-point `a` is in the kernel of the pairing of `c`
exactly when the translation `(t, x) ↦ (t, a(t) x)` of `T ×_S G` fixes the pullback of `c`. Over a
field this is the classical description `K(L) = {a | t_a^*L ≅ L}`. -/
lemma mem_pairingKernel_iff_of_subsingleton [Subsingleton (LineBundleClass T.left)] {a : T ⟶ G} :
    a ∈ pairingKernel c T ↔
      pullback ((fst T G ≫ a) * snd T G).left c = pullback (snd T G).left c :=
  mem_pairingKernel_iff.trans pairing_fst_comp_snd_eq_one_iff

/-- **Powers of points in the kernel.** When the cube class of `c` is trivial, `aⁿ` is in the
kernel of the pairing of `c` exactly when `a` is in the kernel of the pairing of `cⁿ`. -/
lemma zpow_mem_pairingKernel_iff_of_cubeClass_eq_one (hc : cubeClass c = 1) (a : T ⟶ G) (n : ℤ) :
    a ^ n ∈ pairingKernel c T ↔ a ∈ pairingKernel (c ^ n) T := by
  have hl : pairing c (fst T G ≫ a ^ n) (snd T G) = pairing c (fst T G ≫ a) (snd T G) ^ n := by
    rw [GrpObj.comp_zpow, ← pairingHom_apply hc, map_zpow, pow_apply,
      pairingHom_apply]
  rw [mem_pairingKernel_iff, mem_pairingKernel_iff, hl, pairing_zpow]

/-- **Torsion points lie in the kernel of a power.** When the cube class of `c` is trivial, every
`T`-point killed by `n` is in the kernel of the pairing of `cⁿ`. For an abelian scheme this is the
inclusion `A[n] ⊆ K(Lⁿ)`. -/
lemma mem_pairingKernel_zpow_of_zpow_eq_one (hc : cubeClass c = 1) {a : T ⟶ G} {n : ℤ}
    (ha : a ^ n = 1) : a ∈ pairingKernel (c ^ n) T := by
  rw [← zpow_mem_pairingKernel_iff_of_cubeClass_eq_one hc, ha]
  exact one_mem _

end Group

section BaseChange

open scoped CategoryTheory.Obj

variable {S' : AlgebraicGeometry.Scheme.{u}} (s : S' ⟶ S) [GrpObj G]

/-- **Base change of the kernel of the pairing.** Let `G' = S' ×_S G` be the base change of `G`
along `s : S' ⟶ S`, and `c'` the pullback of `c` to `G'`. A `T`-point `a` of `G'`, for `T` over
`S'`, is in the kernel of the pairing of `c'` exactly when the corresponding point of `G` over the
`S`-scheme `T` is in the kernel of the pairing of `c`. -/
lemma mem_pairingKernel_pullback_fst_iff {c : LineBundleClass G.left} {T : Over S'}
    {a : T ⟶ (Over.pullback s).obj G} :
    a ∈ pairingKernel (pullback (Limits.pullback.fst G.hom s) c) T ↔
      ((Over.mapPullbackAdj s).homEquiv T G).symm a ∈ pairingKernel c ((Over.map s).obj T) := by
  let e (X : Over S') := (Over.mapPullbackAdj s).homEquiv X G
  rw [mem_pairingKernel_iff_forall, mem_pairingKernel_iff_forall]
  simp only [pairing_pullback_fst, Adjunction.homEquiv_naturality_left_symm]
  refine ⟨fun h T'' g y ↦ ?_, fun h T₁ g₁ y₁ ↦ h ((Over.map s).map g₁) _⟩
  -- Regard `T''` as a scheme over `S'` through `g`, and the point `y` as a point over it.
  let T₁ : Over S' := Over.mk (g.left ≫ T.hom)
  let i : T'' ⟶ (Over.map s).obj T₁ := Over.homMk (𝟙 T''.left) (by
    simpa [T₁] using Over.w g)
  let y₁ : (Over.map s).obj T₁ ⟶ G := Over.homMk y.left (by
    simpa [T₁] using (Over.w y).trans (Over.w g).symm)
  have h₁ := h (Over.homMk g.left : T₁ ⟶ T) (e T₁ y₁)
  rw [Equiv.symm_apply_apply] at h₁
  have hx :
      i ≫ (Over.map s).map (Over.homMk g.left : T₁ ⟶ T) ≫ (e T).symm a = g ≫ (e T).symm a := by
    ext
    simp [i]
  have hy : i ≫ y₁ = y := by
    ext
    simp [i, y₁]
  rw [← hx, ← hy, ← pullback_pairing, h₁, pullback_one]

/-- A section of `G ×_S T` over `T` lies in the kernel of the pairing of the pullback of `c` exactly
when the corresponding `T`-point of `G` lies in the kernel of the pairing of `c`. -/
lemma sectionsMulEquivPoints_mem_pairingKernel_iff {c : LineBundleClass G.left} {T : Over S}
    {x : 𝟙_ (Over T.left) ⟶ (Over.pullback T.hom).obj G} :
    Over.sectionsMulEquivPoints G T x ∈ pairingKernel c T ↔
      x ∈ pairingKernel (pullback (Limits.pullback.fst G.hom T.hom) c) (𝟙_ (Over T.left)) := by
  let j : (Over.map T.hom).obj (𝟙_ (Over T.left)) ≅ T := Over.isoMk (Iso.refl _)
  have hj : ((Over.mapPullbackAdj T.hom).homEquiv _ G).symm x =
      j.hom ≫ Over.sectionsMulEquivPoints G T x := by
    ext
    simp [j]
  rw [mem_pairingKernel_pullback_fst_iff, hj]
  exact ⟨fun h ↦ comp_mem_pairingKernel h _, fun h ↦ by
    simpa using comp_mem_pairingKernel h j.inv⟩

end BaseChange

end TauCeti.AlgebraicGeometry.LineBundleClass
