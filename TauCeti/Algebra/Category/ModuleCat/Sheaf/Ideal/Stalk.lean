/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
import TauCeti.Topology.Sheaves.Stalks.FiniteFamilies
import Mathlib.Topology.Sheaves.CommRingCat

/-!
# Stalks of ideal sheaves

Let `R` be a sheaf of commutative rings on a topological space `X` and `N ⊆ R` an ideal sheaf. The
germs at a point `x` of the sections of `N` form an ideal `N_x` of the stalk `R_x`
(`SheafOfModules.Submodule.stalkIdeal`). An ideal sheaf is determined by these ideals: a section
of `R` lies in `N` exactly when all its germs do (`mem_sections_iff_forall_germ_mem`). Taking
stalks commutes with sums, products and powers of ideal sheaves.

An ideal sheaf `N` is of finite type exactly when near every point finitely many sections generate
all the stalks (`isFiniteType_iff_exists_finite_stalkIdeal_eq_span`). Hence a section whose germ
generates the stalk at one point generates the stalks at all points nearby
(`exists_le_forall_stalkIdeal_eq_span_singleton`).

For a morphism `R ⟶ f_* S`, where the continuous map `f` induces the topology of its source, the
stalks of the preimage of an ideal sheaf are the preimages of the stalks
(`stalkIdeal_eq_comap_of_isInducing`), and those of the kernel are the kernels of the maps of stalk
rings (`stalkIdeal_eq_ker_of_isInducing`).

These statements apply to any space with a sheaf of commutative rings, in particular to formal
schemes. For quasi-coherent ideal sheaves on a scheme, given by their ideals on affine opens, the
corresponding ideal is `AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal`.

## Main declarations

* `SheafOfModules.Submodule.stalkIdeal`: the stalk of an ideal sheaf, as an ideal of the stalk of
  the sheaf of rings.
* `SheafOfModules.Submodule.mem_sections_iff_forall_germ_mem` and
  `SheafOfModules.Submodule.le_iff_forall_stalkIdeal_le`: membership and inclusion are checked on
  stalks.
* `SheafOfModules.Submodule.stalkIdeal_sup`, `SheafOfModules.Submodule.stalkIdeal_mul`,
  `SheafOfModules.Submodule.stalkIdeal_pow`: stalks of sums, products and powers.
* `SheafOfModules.Submodule.stalkToRing`: the embedding of the stalk of the sheaf of modules `N` in
  the stalk of `R`, with image `N.stalkIdeal x`.
* `SheafOfModules.Submodule.isFiniteType_iff_exists_finite_stalkIdeal_eq_span` and
  `SheafOfModules.Submodule.exists_le_forall_stalkIdeal_eq_span_singleton`: generators of the stalks
  of an ideal sheaf of finite type.
* `SheafOfModules.Submodule.stalkIdeal_eq_comap_of_isInducing` and
  `SheafOfModules.Submodule.stalkIdeal_eq_ker_of_isInducing`: stalks of preimages and of kernels.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, 4.1 and 5.2.
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace TopCat.Presheaf
open TauCeti.SheafOfModules

namespace SheafOfModules.Submodule

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}

/-- The stalk at `x` of an ideal sheaf `N ⊆ R`: the ideal of the stalk `R_x` formed by the germs of
the sections of `N` over the neighbourhoods of `x`. -/
noncomputable def stalkIdeal (N : (SheafOfModules.unit (ringCatSheaf R)).Submodule) (x : X) :
    Ideal ↑(stalk R.obj x) where
  carrier := {a | ∃ (U : Opens X) (hx : x ∈ U), ∃ s ∈ N.sections (op U), germ R.obj U x hx s = a}
  add_mem' := by
    rintro _ _ ⟨U, hxU, s, hs, rfl⟩ ⟨V, hxV, t, ht, rfl⟩
    refine ⟨U ⊓ V, Opens.mem_inf.mpr ⟨hxU, hxV⟩,
      R.obj.map (Opens.infLELeft U V).op s + R.obj.map (Opens.infLERight U V).op t,
      add_mem (N.map_sections_le _ (Ideal.mem_map_of_mem _ hs))
        (N.map_sections_le _ (Ideal.mem_map_of_mem _ ht)), ?_⟩
    rw [map_add, germ_res_apply, germ_res_apply]
  zero_mem' := ⟨⊤, trivial, 0, zero_mem _, map_zero _⟩
  smul_mem' := by
    rintro a _ ⟨U, hxU, s, hs, rfl⟩
    obtain ⟨V, hVU, hxV, r, rfl⟩ := exists_le_germ_eq R.obj a hxU
    refine ⟨V, hxV, r * R.obj.map (CategoryTheory.homOfLE hVU).op s,
      Ideal.mul_mem_left _ _ (N.map_sections_le _ (Ideal.mem_map_of_mem _ hs)), ?_⟩
    rw [map_mul, germ_res_apply, smul_eq_mul]

variable {N N₁ N₂ : (SheafOfModules.unit (ringCatSheaf R)).Submodule} {x : X} {U V : Opens X}

/-- An element of the stalk `R_x` lies in the stalk of `N` exactly when it is the germ of a section
of `N`. -/
lemma mem_stalkIdeal_iff {a : ↑(stalk R.obj x)} : a ∈ N.stalkIdeal x ↔
    ∃ (U : Opens X) (hx : x ∈ U), ∃ s ∈ N.sections (op U), germ R.obj U x hx s = a :=
  Iff.rfl

/-- The germs of a section of `N` lie in the stalks of `N`. -/
lemma germ_mem_stalkIdeal {s : R.obj.obj (op U)} (hs : s ∈ N.sections (op U)) (hx : x ∈ U) :
    germ R.obj U x hx s ∈ N.stalkIdeal x :=
  mem_stalkIdeal_iff.mpr ⟨U, hx, s, hs, rfl⟩

/-- If the germ of a section `s` at `x` lies in the stalk of `N`, then `s` restricts into `N` on a
neighbourhood of `x`. -/
lemma exists_map_mem_sections_of_germ_mem {s : R.obj.obj (op U)} {hx : x ∈ U}
    (h : germ R.obj U x hx s ∈ N.stalkIdeal x) :
    ∃ (V : Opens X) (i : V ⟶ U), x ∈ V ∧ R.obj.map i.op s ∈ N.sections (op V) := by
  obtain ⟨W, hxW, t, ht, hst⟩ := mem_stalkIdeal_iff.mp h
  obtain ⟨V, hxV, iU, iW, hV⟩ := germ_eq R.obj x hx hxW s t hst.symm
  exact ⟨V, iU, hxV, hV ▸ N.map_sections_le iW.op (Ideal.mem_map_of_mem _ ht)⟩

/-- **Ideal sheaves are determined on stalks.** A section of `R` lies in the ideal sheaf `N` exactly
when all its germs lie in the stalks of `N`. -/
lemma mem_sections_iff_forall_germ_mem {s : R.obj.obj (op U)} :
    s ∈ N.sections (op U) ↔ ∀ (x : X) (hx : x ∈ U), germ R.obj U x hx s ∈ N.stalkIdeal x := by
  refine ⟨fun hs x hx ↦ germ_mem_stalkIdeal hs hx, fun h ↦ (mem_sections (R := R)).mpr <|
    N.isSheaf s fun x hx ↦ ?_⟩
  obtain ⟨V, i, hxV, hV⟩ := exists_map_mem_sections_of_germ_mem (h x hx)
  exact ⟨V, i, (mem_sections (R := R)).mp hV, hxV⟩

/-- Inclusion of ideal sheaves is checked on stalks. -/
lemma le_iff_forall_stalkIdeal_le : N₁ ≤ N₂ ↔ ∀ x, N₁.stalkIdeal x ≤ N₂.stalkIdeal x := by
  refine ⟨fun h x a ha ↦ ?_, fun h ↦ (le_iff_sections (R := R)).mpr fun U s hs ↦ ?_⟩
  · obtain ⟨U, hx, s, hs, rfl⟩ := mem_stalkIdeal_iff.mp ha
    exact germ_mem_stalkIdeal ((le_iff_sections (R := R)).mp h _ hs) hx
  · exact mem_sections_iff_forall_germ_mem.mpr fun x hx ↦ h x (germ_mem_stalkIdeal hs hx)

/-- Taking stalks of ideal sheaves preserves inclusion. -/
@[gcongr]
lemma stalkIdeal_mono (h : N₁ ≤ N₂) (x : X) : N₁.stalkIdeal x ≤ N₂.stalkIdeal x :=
  le_iff_forall_stalkIdeal_le.mp h x

/-- Ideal sheaves with the same stalks are equal. -/
lemma ext_stalkIdeal (h : ∀ x, N₁.stalkIdeal x = N₂.stalkIdeal x) : N₁ = N₂ :=
  le_antisymm (le_iff_forall_stalkIdeal_le.mpr fun x ↦ (h x).le)
    (le_iff_forall_stalkIdeal_le.mpr fun x ↦ (h x).ge)

/-- The stalks of the unit ideal sheaf are the unit ideals. -/
@[simp]
lemma stalkIdeal_top (x : X) :
    (⊤ : (SheafOfModules.unit (ringCatSheaf R)).Submodule).stalkIdeal x = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr <| mem_stalkIdeal_iff.mpr
    ⟨⊤, trivial, 1, by rw [top_sections (R := R)]; trivial, map_one _⟩

/-- The stalks of the zero ideal sheaf are zero. -/
@[simp]
lemma stalkIdeal_bot (x : X) :
    (⊥ : (SheafOfModules.unit (ringCatSheaf R)).Submodule).stalkIdeal x = ⊥ := by
  refine le_bot_iff.mp fun a ha ↦ ?_
  obtain ⟨U, hx, s, hs, rfl⟩ := mem_stalkIdeal_iff.mp ha
  rw [bot_sections (R := R), Ideal.mem_bot] at hs
  rw [hs, map_zero]
  exact zero_mem _

/-- The germ of a section over `V` whose restrictions along a covering sieve lie in ideals `I W`
lies in every ideal of the stalk containing the germs of the sections in the ideals `I W`. -/
private lemma germ_mem_of_forall_map_mem {I : ∀ W : Opens X, Ideal (R.obj.obj (op W))}
    {K : Ideal ↑(stalk R.obj x)} (hI : ∀ (W : Opens X) (hx : x ∈ W),
      (I W).map (germ R.obj W x hx).hom ≤ K) {s : R.obj.obj (op V)} (hx : x ∈ V)
    (hs : ∃ S ∈ Opens.grothendieckTopology X V, ∀ ⦃W : Opens X⦄ (f : W ⟶ V), S f →
      R.obj.map f.op s ∈ I W) : germ R.obj V x hx s ∈ K := by
  obtain ⟨S, hS, h⟩ := hs
  obtain ⟨W, f, hf, hxW⟩ := hS x hx
  rw [← germ_res_apply R.obj f x hxW]
  exact hI W hxW (Ideal.mem_map_of_mem _ (h f hf))

/-- The germs of the sections of `N` over a fixed neighbourhood of `x` generate a subideal of the
stalk of `N`. -/
lemma map_germ_sections_le (hx : x ∈ U) :
    (N.sections (op U)).map (germ R.obj U x hx).hom ≤ N.stalkIdeal x :=
  Ideal.map_le_iff_le_comap.mpr fun _ hs ↦ germ_mem_stalkIdeal hs hx

/-- The stalks of a sum of ideal sheaves are the sums of the stalks. -/
@[simp]
lemma stalkIdeal_sup (N₁ N₂ : (SheafOfModules.unit (ringCatSheaf R)).Submodule) (x : X) :
    (N₁ ⊔ N₂).stalkIdeal x = N₁.stalkIdeal x ⊔ N₂.stalkIdeal x := by
  refine le_antisymm (fun a ha ↦ ?_)
    (sup_le (stalkIdeal_mono le_sup_left x) (stalkIdeal_mono le_sup_right x))
  obtain ⟨U, hx, s, hs, rfl⟩ := mem_stalkIdeal_iff.mp ha
  refine germ_mem_of_forall_map_mem (I := fun W ↦ N₁.sections (op W) ⊔ N₂.sections (op W))
    (fun W hxW ↦ ?_) hx ((mem_sup_sections_iff (R := R) _ _).mp hs)
  rw [Ideal.map_sup]
  exact sup_le_sup (map_germ_sections_le hxW) (map_germ_sections_le hxW)

/-- The stalks of a product of ideal sheaves are the products of the stalks. -/
@[simp]
lemma stalkIdeal_mul (N₁ N₂ : (SheafOfModules.unit (ringCatSheaf R)).Submodule) (x : X) :
    (N₁ * N₂).stalkIdeal x = N₁.stalkIdeal x * N₂.stalkIdeal x := by
  refine le_antisymm (fun a ha ↦ ?_) (Ideal.mul_le.mpr fun a ha b hb ↦ ?_)
  · obtain ⟨U, hx, s, hs, rfl⟩ := mem_stalkIdeal_iff.mp ha
    refine germ_mem_of_forall_map_mem (I := fun W ↦ N₁.sections (op W) * N₂.sections (op W))
      (fun W hxW ↦ ?_) hx ((mem_mul_sections_iff (R := R) _ _).mp hs)
    rw [Ideal.map_mul]
    exact Ideal.mul_mono (map_germ_sections_le hxW) (map_germ_sections_le hxW)
  · obtain ⟨U, hxU, s, hs, rfl⟩ := mem_stalkIdeal_iff.mp ha
    obtain ⟨V, hxV, t, ht, rfl⟩ := mem_stalkIdeal_iff.mp hb
    rw [← germ_res_apply R.obj (Opens.infLELeft U V) x ⟨hxU, hxV⟩ s,
      ← germ_res_apply R.obj (Opens.infLERight U V) x ⟨hxU, hxV⟩ t, ← map_mul]
    exact germ_mem_stalkIdeal (sections_mul_sections_le (R := R) _ _ _ (Ideal.mul_mem_mul
      (N₁.map_sections_le _ (Ideal.mem_map_of_mem _ hs))
      (N₂.map_sections_le _ (Ideal.mem_map_of_mem _ ht)))) _

/-- The stalks of a power of an ideal sheaf are the powers of the stalks. -/
@[simp]
lemma stalkIdeal_pow (N : (SheafOfModules.unit (ringCatSheaf R)).Submodule) (n : ℕ) (x : X) :
    (N ^ n).stalkIdeal x = N.stalkIdeal x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_eq_top (R := R), stalkIdeal_top, Ideal.one_eq_top]
  | succ n ih => rw [pow_succ, pow_succ, stalkIdeal_mul, ih]

/-! ### Ideal sheaves of finite type -/

variable (N x) in
/-- The inclusion `N ⟶ R` of an ideal sheaf on the stalks at `x`, with values in the ring `R_x`. It
is injective (`stalkToRing_injective`) with image `N.stalkIdeal x` (`range_stalkToRing`), so it
identifies the stalk of the sheaf of modules `N` with an ideal of `R_x`. -/
noncomputable def stalkToRing :
    ↑(stalk N.toSheafOfModules.val.presheaf x) →ₗ[↑(stalk R.obj x)] ↑(stalk R.obj x) :=
  (PresheafOfModules.unitStalkLinearEquivCommRing x R.obj).symm.toLinearMap ∘ₗ
    PresheafOfModules.stalkMapCommRing (S := R.obj) x N.ι.val

variable (N) in
/-- The map `N_x → R_x` sends the germ of a section of `N` to its germ as a section of `R`. -/
@[simp]
theorem stalkToRing_germ {V : Opens X} (hxV : x ∈ V) (m : N.toSheafOfModules.val.obj (op V)) :
    dsimp% only [sheafCompose_obj_obj, PresheafOfModules.presheaf_obj_coe, Functor.comp_obj,
      CommRingCat.forgetToRingCat_obj]
    (N.stalkToRing x (germ N.toSheafOfModules.val.presheaf V x hxV m) =
      germ R.obj V x hxV m.val) :=
  (congrArg _ (PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x N.ι.val V hxV m)).trans
    (PresheafOfModules.unitStalkLinearEquivCommRing_symm_germ x R.obj V hxV m.val)

variable (N x) in
/-- The stalk of an ideal sheaf injects into the stalk of the sheaf of rings. -/
theorem stalkToRing_injective : Function.Injective (N.stalkToRing x) :=
  (PresheafOfModules.unitStalkLinearEquivCommRing x R.obj).symm.injective.comp
    ((mono_iff_forall_injective_stalkMapCommRing N.ι).mp inferInstance x)

variable (N x) in
/-- The image of the stalk of the sheaf of modules `N` in `R_x` is the ideal `N.stalkIdeal x`. -/
@[simp]
theorem range_stalkToRing : LinearMap.range (N.stalkToRing x) = N.stalkIdeal x := by
  ext a
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨V, hxV, m, rfl⟩ := exists_germ_eq _ t
    exact (stalkToRing_germ N hxV m).symm ▸
      germ_mem_stalkIdeal ((mem_sections (R := R)).mpr m.property) hxV
  · intro ha
    obtain ⟨V, hxV, s, hs, rfl⟩ := mem_stalkIdeal_iff.mp ha
    exact ⟨_, stalkToRing_germ N hxV ⟨s, (mem_sections (R := R)).mp hs⟩⟩

/-- **Ideal sheaves of finite type on stalks.** An ideal sheaf `N` is of finite type exactly when
near every point the stalks of `N` are generated by the germs of finitely many sections. -/
theorem isFiniteType_iff_exists_finite_stalkIdeal_eq_span :
    N.toSheafOfModules.IsFiniteType ↔ ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      ∃ S : Set (R.obj.obj (op U)), S.Finite ∧
        ∀ (y : X) (hy : y ∈ U), N.stalkIdeal y = Ideal.span (germ R.obj U y hy '' S) := by
  have key {U : Opens X} {I : Type u} (s : I → N.toSheafOfModules.val.obj (op U)) (y : X)
      (hy : y ∈ U) : Submodule.span ↑(stalk R.obj y)
        (Set.range fun i ↦ germ N.toSheafOfModules.val.presheaf U y hy (s i)) = ⊤ ↔
      N.stalkIdeal y = Ideal.span (germ R.obj U y hy '' Set.range fun i ↦ (s i).val) := by
    rw [← (Submodule.map_injective_of_injective (stalkToRing_injective N y)).eq_iff,
      Submodule.map_span, Submodule.map_top, range_stalkToRing, ← Set.range_comp, eq_comm]
    refine Eq.congr_right (Eq.trans (congrArg (fun v ↦ Submodule.span _ (Set.range v))
      (funext fun i ↦ stalkToRing_germ N hy (s i))) (congrArg _ (Set.range_comp _ _)))
  refine ⟨fun h x ↦ ?_, fun h ↦ .of_exists_span_germ_eq_top fun x ↦ ?_⟩
  · obtain ⟨U, hx, n, s, hs⟩ := isFiniteType_iff_exists_span_germ_eq_top.mp h x
    exact ⟨U, hx, _, Set.finite_range fun i : ULift (Fin n) ↦ (s i.down).val, fun y hy ↦
      (key (s ∘ ULift.down) y hy).mp ((congrArg _ (Equiv.ulift.surjective.range_comp _)).trans
        (hs y hy))⟩
  · obtain ⟨U, hx, S, hS, h⟩ := h x
    have hSN (t : S) : t.val ∈ N.toSubmodule.obj (op U) := (mem_sections (R := R)).mp <|
      mem_sections_iff_forall_germ_mem.mpr fun y hy ↦
        (h y hy).ge (Ideal.subset_span ⟨t, t.property, rfl⟩)
    exact ⟨U, hx, S, hS.to_subtype, fun t ↦ (⟨t.val, hSN t⟩ : N.toSubmodule.obj (op U)),
      fun y hy ↦ (key _ y hy).mpr <| (h y hy).trans (by rw [Subtype.range_coe])⟩

/-- **Spreading a generator.** Suppose that finitely many sections over `U` generate the stalks of
`N` on `U`. If the germ at `x` of a section `t` generates the stalk of `N` at `x`, then the germs of
`t` generate the stalks of `N` at all points near `x`. -/
theorem exists_le_forall_stalkIdeal_eq_span_singleton {S : Set (R.obj.obj (op U))} (hS : S.Finite)
    (hNS : ∀ (y : X) (hy : y ∈ U), N.stalkIdeal y = Ideal.span (germ R.obj U y hy '' S))
    (hx : x ∈ U) {W : Opens X} (hxW : x ∈ W) {t : R.obj.obj (op W)}
    (ht : N.stalkIdeal x = Ideal.span {germ R.obj W x hxW t}) :
    ∃ V : Opens X, x ∈ V ∧ ∃ hVW : V ≤ W, ∀ (y : X) (hy : y ∈ V),
      N.stalkIdeal y = Ideal.span {germ R.obj W y (hVW hy) t} := by
  -- near `x`, the section `t` lies in `N` and divides every generator
  have h₁ : ∀ᶠ y in nhds x, ∃ hy : y ∈ W, germ R.obj W y hy t ∈ N.stalkIdeal y := by
    obtain ⟨V, i, hxV, hV⟩ := exists_map_mem_sections_of_germ_mem
      (ht ▸ Ideal.mem_span_singleton_self _ : germ R.obj W x hxW t ∈ N.stalkIdeal x)
    refine Filter.eventually_of_mem (V.isOpen.mem_nhds hxV) fun y hy ↦ ⟨i.le hy, ?_⟩
    rw [← germ_res_apply R.obj i y hy]
    exact germ_mem_stalkIdeal hV hy
  have h₂ : ∀ s ∈ S, ∀ᶠ y in nhds x, ∃ (hyU : y ∈ U) (hyW : y ∈ W),
      germ R.obj W y hyW t ∣ germ R.obj U y hyU s := fun s hs ↦ by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp <|
      ((hNS x hx).symm.trans ht).le (Ideal.subset_span ⟨s, hs, rfl⟩)
    obtain ⟨V, hxV, i, j, r, -, hr⟩ := exists_germ_eq_and_mul_map_eq R.obj ha
    refine Filter.eventually_of_mem (V.isOpen.mem_nhds hxV) fun y hy ↦
      ⟨i.le hy, j.le hy, Dvd.intro_left (germ R.obj V y hy r) ?_⟩
    rw [← germ_res_apply R.obj j y hy, ← map_mul, hr, germ_res_apply]
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.mp
    ((U.isOpen.eventually_mem hx).and (h₁.and (hS.eventually_all.mpr h₂)))
  refine ⟨⟨V, hVo⟩, hxV, fun y hy ↦ (hV y hy).2.1.1, fun y hy ↦ le_antisymm ?_ ?_⟩
  · rw [hNS y (hV y hy).1, Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact Ideal.mem_span_singleton.mpr ((hV y hy).2.2 s hs).2.2
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (hV y hy).2.1.2

/-! ### Stalks of preimages and kernels -/

section Kernel

variable {Y : TopCat.{u}} {S : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (c : R.obj ⟶ (TopCat.Presheaf.pushforward CommRingCat.{u} f).obj S.obj)

/-- **Stalks of a preimage.** Let `N` be the preimage of an ideal sheaf `K` of `S` under a morphism
`c : R ⟶ f_* S`. If the topology of `Y` is induced along `f`, for instance if `f` is a closed
embedding, then the stalk of `N` at `f y` is the preimage of the stalk of `K` at `y` under the map
`ρ : R_{f(y)} → S_y` induced by `c` on stalks. -/
theorem stalkIdeal_eq_comap_of_isInducing {K : (SheafOfModules.unit (ringCatSheaf S)).Submodule}
    (hN : ∀ (U : Opens X) (s : R.obj.obj (op U)),
      s ∈ N.sections (op U) ↔ c.app (op U) s ∈ K.sections (op ((Opens.map f).obj U)))
    (hf : Topology.IsInducing f) {y : Y} (ρ : stalk R.obj (f y) ⟶ stalk S.obj y)
    (hρ : ∀ (U : Opens X) (hy : f y ∈ U) (s : R.obj.obj (op U)),
      ρ (germ R.obj U (f y) hy s) = germ S.obj ((Opens.map f).obj U) y hy (c.app (op U) s)) :
    N.stalkIdeal (f y) = (K.stalkIdeal y).comap ρ.hom := by
  ext a
  constructor
  · intro h
    obtain ⟨U, hyU, s, hs, rfl⟩ := mem_stalkIdeal_iff.mp h
    exact Ideal.mem_comap.mpr <| (hρ U hyU s).symm ▸ germ_mem_stalkIdeal ((hN U s).mp hs) hyU
  · intro h
    obtain ⟨U, hyU, s, rfl⟩ := exists_germ_eq R.obj a
    obtain ⟨W, i, hyW, hW⟩ := exists_map_mem_sections_of_germ_mem
      (hρ U hyU s ▸ Ideal.mem_comap.mp h)
    -- the neighbourhood `W` of `y` is the preimage of some `V`
    obtain ⟨V, hV, hVW⟩ := hf.isOpen_iff.mp W.isOpen
    obtain rfl : (Opens.map f).obj ⟨V, hV⟩ = W := Opens.ext hVW
    let k := Opens.infLELeft U ⟨V, hV⟩
    let l := (Opens.map f).map (Opens.infLERight U ⟨V, hV⟩)
    rw [← germ_res_apply R.obj k (f y) ⟨hyU, hyW⟩]
    refine germ_mem_stalkIdeal ((hN _ _).mpr ?_) _
    -- the restriction maps of `f_* S` are by definition those of `S` along `(Opens.map f).map _`
    have hc : c.app (op _) (R.obj.map k.op s) =
        S.obj.map ((Opens.map f).map k).op (c.app (op U) s) := c.naturality_apply k.op s
    rw [hc, Subsingleton.elim ((Opens.map f).map k) (l ≫ i), op_comp, Functor.map_comp,
      CommRingCat.comp_apply]
    exact K.map_sections_le l.op (Ideal.mem_map_of_mem _ hW)

variable (hN : ∀ (U : Opens X) (s : R.obj.obj (op U)), s ∈ N.sections (op U) ↔ c.app (op U) s = 0)
include hN

/-- **Stalks of a kernel.** Let `N` be the kernel of a morphism `c : R ⟶ f_* S`. If the topology of
`Y` is induced along `f`, for instance if `f` is a closed embedding, then the stalk of `N` at `f y`
is the kernel of the map `ρ : R_{f(y)} → S_y` induced by `c` on stalks. -/
theorem stalkIdeal_eq_ker_of_isInducing (hf : Topology.IsInducing f) {y : Y}
    (ρ : stalk R.obj (f y) ⟶ stalk S.obj y)
    (hρ : ∀ (U : Opens X) (hy : f y ∈ U) (s : R.obj.obj (op U)),
      ρ (germ R.obj U (f y) hy s) = germ S.obj ((Opens.map f).obj U) y hy (c.app (op U) s)) :
    N.stalkIdeal (f y) = RingHom.ker ρ.hom := by
  rw [stalkIdeal_eq_comap_of_isInducing c (K := ⊥)
    (fun U s ↦ (hN U s).trans (by rw [bot_sections (R := S), Ideal.mem_bot])) hf ρ hρ,
    stalkIdeal_bot, RingHom.ker_eq_comap_bot]

/-- The kernel of a morphism `c : R ⟶ f_* S` is the unit ideal at the points outside the closure of
the image of `f`. -/
theorem stalkIdeal_eq_top_of_notMem_closure_range {x : X} (hx : x ∉ closure (Set.range f)) :
    N.stalkIdeal x = ⊤ := by
  let U : Opens X := ⟨(closure (Set.range f))ᶜ, isClosed_closure.isOpen_compl⟩
  have hU : (Opens.map f).obj U = ⊥ :=
    Opens.ext (Set.eq_empty_of_forall_notMem fun z hz ↦ hz (subset_closure ⟨z, rfl⟩))
  -- the sections of `S` over the empty open `f⁻¹ U` form the zero ring
  have : Subsingleton (S.obj.obj (op ((Opens.map f).obj U))) :=
    CommRingCat.subsingleton_of_isTerminal (TopCat.Sheaf.isTerminalOfEqEmpty S hU)
  exact (Ideal.eq_top_iff_one _).mpr <| map_one (germ R.obj U x hx).hom ▸
    germ_mem_stalkIdeal ((hN U 1).mpr (this.elim _ _)) hx

end Kernel

end SheafOfModules.Submodule
