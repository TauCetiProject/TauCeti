/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Annihilator
public import TauCeti.AlgebraicGeometry.FormalScheme.IdealSheaf
public import TauCeti.AlgebraicGeometry.FormalScheme.Modules
public import TauCeti.AlgebraicGeometry.FormalScheme.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic

/-!
# Formal support of modules on a formal scheme

Let `X` be a formal scheme and `Y = V(𝒥)` the closed formal subscheme cut out by an ideal sheaf
`𝒥`. The underlying space of `X` is too coarse to say that an `𝒪_X`-module lives on `Y`: on
`Spf ℤ_p` every nonzero coherent module has support the whole one-point space, which is also the
underlying space of `V(p)`. An `𝒪_X`-module `F` is therefore called *formally supported* on `Y` if
locally on `X` it is killed by a power of `𝒥`
(`TauCeti.FormalScheme.IdealSheafData.formallySupported`).

If `X` is quasi-compact, or only `Y`, a single power of `𝒥` kills `F`
(`formallySupported_iff_exists_pow_le_annihilator`,
`formallySupported_iff_exists_pow_le_annihilator_of_isCompact`), and on any `X` finitely many
modules formally supported on `Y` are killed by a common power of `𝒥` near each point
(`exists_forall_ofOpen_mul_pow_le_annihilator`). If `𝒥` and `F` are of finite type, then `F` is
formally supported on `Y` exactly when a power of `𝒥_x` kills `F_x` for every point `x`, where the
power may depend on `x` (`formallySupported_iff_forall_exists_stalkIdeal_pow_le`). The modules
formally supported on `Y` form a Serre class of the abelian category of `𝒪_X`-modules, so they are
closed under submodules, quotients and extensions, and the class depends only on the powers of `𝒥`:
it grows with `Y` (`formallySupported_anti`) and does not change when `𝒥` is replaced by `𝒥 ^ n`
with `n ≠ 0` (`formallySupported_pow`) or, more generally, by an ideal sheaf with locally comparable
powers (`formallySupported_le_of_forall_exists_pow_le`). A module is formally supported on an
intersection `V(𝒥 ⊔ 𝒦)` exactly when it is formally supported on both `V(𝒥)` and `V(𝒦)`
(`formallySupported_sup`).

The structure sheaf is formally supported on `Y` exactly when `𝒥` is locally nilpotent
(`formallySupported_unit_iff`), and the quotients `𝒪_X ⧸ 𝒥 ^ n` always are
(`formallySupported_cokernel_pow_ι`). For the operations on modules:

* a tensor product of modules formally supported on `V(𝒥)` and `V(𝒦)` is formally supported on
  the intersection `V(𝒥 ⊔ 𝒦)` (`formallySupported_sup_tensorObj`);
* for a morphism `f : X ⟶ Y` of formal schemes, the inverse image of a module formally supported
  on `V(𝒥)` is formally supported on the inverse image `V(𝒥 · 𝒪_X)`
  (`formallySupported_extension_pullback`), and direct images along a morphism whose kernel
  contains a power of `𝒥`, such as the inclusion of `V(𝒥 ^ n)`, are formally supported on `V(𝒥)`
  (`formallySupported_pushforward_of_pow_le_ker`);
* if `f` is a closed immersion and the direct image of a module is formally supported on `V(𝒥)`,
  then the module is formally supported on `V(𝒥 · 𝒪_X)`
  (`formallySupported_extension_of_pushforward`).

Inclusions between classes of formally supported modules are preserved by inverse image of the
closed formal subschemes (`formallySupported_extension_mono`), and by restriction to closed formal
subschemes (`formallySupported_extension_ker_le_of_comp_eq`).

No finiteness is assumed on the modules; for coherent modules on a noetherian formal scheme this is
the notion of support used for `K`-theory with supports.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  Appendix B.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry
open SheafOfModules.Submodule

namespace TauCeti.FormalScheme.IdealSheafData

variable {X Y : FormalScheme.{u}} {𝒥 𝒦 : X.IdealSheafData} {F G : X.Modules}

/-- The `𝒪_X`-modules formally supported on the closed formal subscheme `V(𝒥)` of an ideal sheaf
`𝒥`: every point of `X` has an open neighbourhood `U` over which some power of `𝒥` kills `F`. -/
def formallySupported (𝒥 : X.IdealSheafData) : ObjectProperty X.Modules := fun F ↦
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ n : ℕ, ∀ V ≤ U, ∀ s ∈ (𝒥 ^ n).sections (op V),
    ∀ m : F.val.obj (op V), (s : X.sheaf.obj.obj (op V)) • m = 0

/-- `F` is formally supported on `V(𝒥)` exactly when, locally on `X`, a power of `𝒥` lies in the
annihilator of `F`; the condition over the open set `U` is expressed by the ideal sheaf
`SheafOfModules.Submodule.ofOpen X.sheaf U`. -/
theorem formallySupported_iff :
    𝒥.formallySupported F ↔ ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ n : ℕ,
      ofOpen X.sheaf U * 𝒥 ^ n ≤ SheafOfModules.annihilator (R := X.sheaf) F := by
  refine forall_congr' fun x ↦ exists_congr fun U ↦ and_congr_right fun _ ↦ exists_congr fun n ↦ ?_
  rw [ofOpen_mul_le_iff (R := X.sheaf)]
  refine ⟨fun h V hV s hs ↦
      (SheafOfModules.mem_annihilator_sections_iff (R := X.sheaf)).mpr fun W f m ↦ ?_,
    fun h V hV s hs m ↦ SheafOfModules.smul_eq_zero_of_mem_annihilator (R := X.sheaf) (h V hV hs) m⟩
  exact h W.unop (f.unop.le.trans hV) _
    (map_sections_le (R := X.sheaf) _ f (Ideal.mem_map_of_mem _ hs)) m

/-- The exponents in the definition of formal support can be taken as large as desired, in
particular positive. -/
theorem formallySupported_iff_exists_ge (n₀ : ℕ) :
    𝒥.formallySupported F ↔ ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ n ≥ n₀,
      ofOpen X.sheaf U * 𝒥 ^ n ≤ SheafOfModules.annihilator (R := X.sheaf) F := by
  rw [formallySupported_iff]
  refine forall_congr' fun x ↦ exists_congr fun U ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    exact ⟨max n n₀, le_max_right _ _, (mul_mono (R := X.sheaf) _ _ le_rfl
      (SheafOfModules.Submodule.pow_le_pow_right (R := X.sheaf) _ (le_max_left _ _))).trans hn⟩
  · exact fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩

/-- Finitely many modules formally supported on `V(𝒥)` are killed, near a given point, by one common
power of `𝒥`. -/
theorem exists_forall_ofOpen_mul_pow_le_annihilator {ι : Type*} {F : ι → X.Modules}
    {t : Finset ι} (hF : ∀ i ∈ t, 𝒥.formallySupported (F i)) (x : X) :
    ∃ U : Opens X, x ∈ U ∧ ∃ n : ℕ, ∀ i ∈ t,
      ofOpen X.sheaf U * 𝒥 ^ n ≤ SheafOfModules.annihilator (R := X.sheaf) (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨⊤, trivial, 0, by simp⟩
  | insert i t _ ih =>
    obtain ⟨U, hxU, m, hm⟩ := ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    obtain ⟨V, hxV, n, hn⟩ := formallySupported_iff.mp (hF i (Finset.mem_insert_self i t)) x
    refine ⟨U ⊓ V, ⟨hxU, hxV⟩, m ⊔ n, fun j hj ↦ ?_⟩
    obtain rfl | hj := Finset.mem_insert.mp hj
    · exact (mul_mono (R := X.sheaf) _ _ (ofOpen_mono (R := X.sheaf) inf_le_right)
        (SheafOfModules.Submodule.pow_le_pow_right (R := X.sheaf) _ le_sup_right)).trans hn
    · exact (mul_mono (R := X.sheaf) _ _ (ofOpen_mono (R := X.sheaf) inf_le_left)
        (SheafOfModules.Submodule.pow_le_pow_right (R := X.sheaf) _ le_sup_left)).trans (hm j hj)

/-- A module killed by a power of `𝒥` is formally supported on `V(𝒥)`. -/
theorem formallySupported_of_pow_le_annihilator {n : ℕ}
    (h : 𝒥 ^ n ≤ SheafOfModules.annihilator (R := X.sheaf) F) : 𝒥.formallySupported F :=
  formallySupported_iff.mpr fun _ ↦
    ⟨⊤, trivial, n, (mul_le_right (R := X.sheaf) _ _).trans h⟩

/-- Formal support transfers along an inclusion of annihilators: if every section killing `F` kills
`G` and `F` is formally supported on `V(𝒥)`, then so is `G`. -/
theorem formallySupported_of_annihilator_le
    (h : SheafOfModules.annihilator (R := X.sheaf) F ≤ SheafOfModules.annihilator (R := X.sheaf) G)
    (hF : 𝒥.formallySupported F) : 𝒥.formallySupported G :=
  formallySupported_iff.mpr fun x ↦
    let ⟨U, hx, n, hn⟩ := formallySupported_iff.mp hF x
    ⟨U, hx, n, hn.trans h⟩

/-- If a power of `𝒥` kills `F` over an open set, then its stalks at the points of this open set
kill the stalks of `F`. -/
private theorem stalkIdeal_pow_le_annihilator_of_ofOpen_mul_pow_le {U : Opens X} {n : ℕ}
    (h : ofOpen X.sheaf U * 𝒥 ^ n ≤ SheafOfModules.annihilator (R := X.sheaf) F) {x : X}
    (hx : x ∈ U) : 𝒥.stalkIdeal (R := X.sheaf) x ^ n ≤
      Module.annihilator ↑(X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk F.val.presheaf x) := by
  have h1 : (ofOpen X.sheaf U).stalkIdeal x = ⊤ := (Ideal.eq_top_iff_one _).mpr <|
    map_one (X.presheaf.germ U x hx).hom ▸ germ_mem_stalkIdeal (R := X.sheaf)
      ((ofOpen_sections_eq_top (R := X.sheaf) le_rfl).ge trivial) hx
  have := SheafOfModules.le_annihilator_iff_forall_stalkIdeal_le.mp h x
  rwa [stalkIdeal_mul, stalkIdeal_pow, h1, Ideal.top_mul] at this

/-- **Formal support is checked on stalks.** Let `𝒥` be an ideal sheaf and `F` a module, both of
finite type. Then `F` is formally supported on `V(𝒥)` exactly when each stalk of `F` is killed by a
power of the stalk of `𝒥`. It does not suffice that the stalks of `F` vanish at the points outside
`V(𝒥)`: for `𝒥 = (p)` this holds for every module on `Spf ℤ_p`. -/
theorem formallySupported_iff_forall_exists_stalkIdeal_pow_le [𝒥.toSheafOfModules.IsFiniteType]
    [F.IsFiniteType] :
    𝒥.formallySupported F ↔ ∀ x : X, ∃ n : ℕ, 𝒥.stalkIdeal (R := X.sheaf) x ^ n ≤
      Module.annihilator ↑(X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk F.val.presheaf x) := by
  rw [formallySupported_iff]
  refine forall_congr' fun x ↦ ⟨fun ⟨U, hxU, n, hn⟩ ↦
    ⟨n, stalkIdeal_pow_le_annihilator_of_ofOpen_mul_pow_le hn hxU⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨U, hxU, hU⟩ := exists_ofOpen_mul_le_of_stalkIdeal_le (R := X.sheaf) (N := 𝒥 ^ n)
    (((stalkIdeal_pow (R := X.sheaf) 𝒥 n x).trans_le hn).trans_eq
      (SheafOfModules.stalkIdeal_annihilator (R := X.sheaf) F x).symm)
  exact ⟨U, hxU, n, hU⟩

/-- **A uniform exponent.** If `𝒥` is the unit ideal at the points outside a compact set `K`, a
module is formally supported on `V(𝒥)` exactly when one power of `𝒥` kills it. -/
theorem formallySupported_iff_exists_pow_le_annihilator_of_isCompact {K : Set X} (hK : IsCompact K)
    (h𝒥 : ∀ x ∉ K, 𝒥.stalkIdeal (R := X.sheaf) x = ⊤) :
    𝒥.formallySupported F ↔ ∃ n, 𝒥 ^ n ≤ SheafOfModules.annihilator (R := X.sheaf) F := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hn⟩ ↦ formallySupported_of_pow_le_annihilator hn⟩
  choose U hxU n hn using formallySupported_iff.mp h
  have hU {x y : X} (hy : y ∈ U x) := stalkIdeal_pow_le_annihilator_of_ofOpen_mul_pow_le (hn x) hy
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x ↦ (U x : Set X))
    (fun x ↦ (U x).isOpen) fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
  refine ⟨t.sup n, SheafOfModules.le_annihilator_iff_forall_stalkIdeal_le.mpr fun y ↦ ?_⟩
  rw [stalkIdeal_pow]
  by_cases hy : y ∈ K
  · obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact (Ideal.pow_le_pow_right (Finset.le_sup (f := n) hxt)).trans (hU hyx)
  · exact le_top.trans ((Ideal.top_pow _ (n y)).ge.trans (h𝒥 y hy ▸ hU (hxU y)))

/-- **A uniform exponent.** On a quasi-compact formal scheme, in particular on a noetherian one, a
module is formally supported on `V(𝒥)` exactly when one power of `𝒥` kills it. -/
theorem formallySupported_iff_exists_pow_le_annihilator [CompactSpace X] :
    𝒥.formallySupported F ↔ ∃ n, 𝒥 ^ n ≤ SheafOfModules.annihilator (R := X.sheaf) F :=
  formallySupported_iff_exists_pow_le_annihilator_of_isCompact isCompact_univ
    fun x hx ↦ (hx (Set.mem_univ x)).elim

/-! ### The Serre class -/

/-- The modules formally supported on `V(𝒥)` form a Serre class: they contain the zero module and
are closed under submodules, quotients and extensions. If powers `𝒥 ^ a` and `𝒥 ^ b` kill the
outer terms of a short exact sequence, then `𝒥 ^ (a + b)` kills the middle one. -/
instance isSerreClass_formallySupported (𝒥 : X.IdealSheafData) :
    𝒥.formallySupported.IsSerreClass where
  exists_zero := ⟨_, isZero_zero X.Modules, formallySupported_of_pow_le_annihilator (n := 0)
    (le_top.trans_eq
      ((SheafOfModules.annihilator_eq_top_iff (R := X.sheaf)).mpr (isZero_zero _)).symm)⟩
  prop_of_mono φ _ := formallySupported_of_annihilator_le
    (SheafOfModules.annihilator_le_of_mono (R := X.sheaf) φ)
  prop_of_epi φ _ := formallySupported_of_annihilator_le
    (SheafOfModules.annihilator_le_of_epi (R := X.sheaf) φ)
  prop_X₂_of_shortExact {S} hS h₁ h₃ := formallySupported_iff.mpr fun x ↦ by
    obtain ⟨U, hxU, a, ha⟩ := formallySupported_iff.mp h₁ x
    obtain ⟨V, hxV, b, hb⟩ := formallySupported_iff.mp h₃ x
    refine ⟨U ⊓ V, ⟨hxU, hxV⟩, a + b, ?_⟩
    rw [← ofOpen_mul_ofOpen (R := X.sheaf), pow_add, mul_mul_mul_comm]
    exact (mul_mono (R := X.sheaf) _ _ ha hb).trans
      (SheafOfModules.annihilator_mul_annihilator_le_of_exact (R := X.sheaf) hS.exact)

/-! ### Changing the ideal sheaf -/

/-- If locally on `X` a power of `𝒦` lies in `𝒥`, as when `V(𝒥) ⊆ V(𝒦)` or when `𝒥` and `𝒦` are
coherent with the same radical, then every module formally supported on `V(𝒥)` is formally
supported on `V(𝒦)`. -/
theorem formallySupported_le_of_forall_exists_pow_le
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ m : ℕ, ∀ V ≤ U,
      (𝒦 ^ m).sections (op V) ≤ 𝒥.sections (op V)) :
    𝒥.formallySupported ≤ 𝒦.formallySupported := fun F hF ↦
  formallySupported_iff.mpr fun x ↦ by
    obtain ⟨U, hxU, m, hm⟩ := h x
    obtain ⟨V, hxV, n, hn⟩ := formallySupported_iff.mp hF x
    refine ⟨U ⊓ V, ⟨hxU, hxV⟩, m * n, (ofOpen_mul_le_iff (R := X.sheaf) _ _ _).mpr
      fun W hW s hs ↦ (ofOpen_mul_le_iff (R := X.sheaf) _ _ _).mp hn W (hW.trans inf_le_right) ?_⟩
    -- a section of `(𝒦 ^ m) ^ n` lies locally in the `n`-th powers of the sections of `𝒦 ^ m`
    rw [pow_mul] at hs
    obtain ⟨S, hS, h⟩ := (mem_pow_sections_iff (R := X.sheaf) _ _).mp hs
    exact (mem_pow_sections_iff (R := X.sheaf) _ _).mpr ⟨S, hS, fun W' f hf ↦
      Ideal.pow_right_mono (hm W' (f.le.trans (hW.trans inf_le_left))) n (h f hf)⟩

/-- Formal support grows with the closed formal subscheme: if `𝒦 ≤ 𝒥`, then a module formally
supported on `V(𝒥)` is formally supported on the larger `V(𝒦)`. -/
theorem formallySupported_anti (h : 𝒦 ≤ 𝒥) : 𝒥.formallySupported ≤ 𝒦.formallySupported :=
  formallySupported_le_of_forall_exists_pow_le fun _ ↦ ⟨⊤, trivial, 1, fun V _ ↦ by
    rw [pow_one]
    exact (le_iff_sections (R := X.sheaf)).mp h _⟩

/-- An ideal sheaf and its nonzero powers have the same formally supported modules. -/
theorem formallySupported_pow (𝒥 : X.IdealSheafData) {n : ℕ} (hn : n ≠ 0) :
    (𝒥 ^ n).formallySupported = 𝒥.formallySupported :=
  le_antisymm
    (formallySupported_le_of_forall_exists_pow_le fun _ ↦ ⟨⊤, trivial, n, fun _ _ ↦ le_rfl⟩)
    (formallySupported_anti ((SheafOfModules.Submodule.pow_le_pow_right (R := X.sheaf) 𝒥
      (Nat.one_le_iff_ne_zero.mpr hn)).trans_eq (pow_one 𝒥)))

/-- A module is formally supported on the intersection `V(𝒥 ⊔ 𝒦)` exactly when it is formally
supported on both `V(𝒥)` and `V(𝒦)`: locally, if `𝒥 ^ a` and `𝒦 ^ b` kill it, so does
`(𝒥 ⊔ 𝒦) ^ (a + b)`. -/
@[simp]
theorem formallySupported_sup :
    (𝒥 ⊔ 𝒦).formallySupported = 𝒥.formallySupported ⊓ 𝒦.formallySupported := by
  refine le_antisymm (le_inf (formallySupported_anti le_sup_left)
    (formallySupported_anti le_sup_right)) fun F ⟨hJ, hK⟩ ↦ formallySupported_iff.mpr fun x ↦ ?_
  obtain ⟨U, hxU, a, ha⟩ := formallySupported_iff.mp hJ x
  obtain ⟨V, hxV, b, hb⟩ := formallySupported_iff.mp hK x
  refine ⟨U ⊓ V, ⟨hxU, hxV⟩, a + b, ?_⟩
  refine (mul_mono (R := X.sheaf) _ _ le_rfl
    (sup_pow_add_le_pow_sup_pow (R := X.sheaf) 𝒥 𝒦 a b)).trans ?_
  rw [← add_eq_sup, mul_add, add_eq_sup]
  exact sup_le
    ((mul_mono (R := X.sheaf) _ _ (ofOpen_mono (R := X.sheaf) inf_le_left) le_rfl).trans ha)
    ((mul_mono (R := X.sheaf) _ _ (ofOpen_mono (R := X.sheaf) inf_le_right) le_rfl).trans hb)

/-- Every module is formally supported on `X = V(0)`. -/
@[simp]
theorem formallySupported_bot : (⊥ : X.IdealSheafData).formallySupported = ⊤ :=
  top_le_iff.mp fun _ _ ↦ formallySupported_of_pow_le_annihilator (n := 1)
    ((pow_one (⊥ : X.IdealSheafData)).trans_le bot_le)

/-- Only the zero module is formally supported on the empty formal subscheme `V(𝒪_X)`. -/
@[simp]
theorem formallySupported_top_iff : (⊤ : X.IdealSheafData).formallySupported F ↔ IsZero F := by
  refine ⟨fun h ↦ (SheafOfModules.annihilator_eq_top_iff (R := X.sheaf)).mp ?_,
    fun h ↦ ObjectProperty.prop_of_isZero _ h⟩
  refine top_le_iff.mp (le_of_forall_exists_ofOpen_mul_le (R := X.sheaf) fun x ↦ ?_)
  obtain ⟨U, hxU, n, hn⟩ := formallySupported_iff.mp h x
  rw [← one_eq_top (R := X.sheaf), one_pow] at hn
  exact ⟨U, hxU, hn⟩

/-! ### Structure sheaves -/

/-- The structure sheaf is formally supported on `V(𝒥)` exactly when `𝒥` is locally nilpotent. -/
theorem formallySupported_unit_iff :
    𝒥.formallySupported (SheafOfModules.unit X.ringCatSheaf) ↔
      ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ n : ℕ, ∀ V ≤ U, (𝒥 ^ n).sections (op V) = ⊥ := by
  rw [formallySupported_iff]
  simp only [SheafOfModules.annihilator_unit (R := X.sheaf), ofOpen_mul_le_iff (R := X.sheaf),
    bot_sections (R := X.sheaf), le_bot_iff]
  -- both sides now agree, up to unfolding `X.ringCatSheaf` to the ring sheaf underlying `X.sheaf`
  exact Iff.rfl

/-- The structure sheaf `𝒪_X ⧸ 𝒥 ^ n` of the closed formal subscheme `V(𝒥 ^ n)`, as an
`𝒪_X`-module, is formally supported on `V(𝒥)`. -/
theorem formallySupported_cokernel_pow_ι (𝒥 : X.IdealSheafData) (n : ℕ) :
    𝒥.formallySupported (cokernel (𝒥 ^ n).ι) :=
  formallySupported_of_pow_le_annihilator
    (SheafOfModules.annihilator_cokernel_ι (R := X.sheaf) (𝒥 ^ n)).ge

/-! ### Tensor products -/

/-- Tensoring a module formally supported on `V(𝒥)` with any module gives a module formally
supported on `V(𝒥)`. -/
theorem formallySupported_tensorObj_left (hF : 𝒥.formallySupported F) (G : X.Modules) :
    𝒥.formallySupported (F ⊗ G) :=
  formallySupported_of_annihilator_le
    (SheafOfModules.annihilator_le_annihilator_tensorObj_left (R := X.sheaf) F G) hF

/-- Tensoring any module with a module formally supported on `V(𝒥)` gives a module formally
supported on `V(𝒥)`. -/
theorem formallySupported_tensorObj_right (F : X.Modules) (hG : 𝒥.formallySupported G) :
    𝒥.formallySupported (F ⊗ G) :=
  ObjectProperty.prop_of_iso _ (β_ G F) (formallySupported_tensorObj_left hG F)

/-- The tensor product of modules formally supported on `V(𝒥)` and `V(𝒦)` is formally supported on
the intersection `V(𝒥 ⊔ 𝒦)`. -/
theorem formallySupported_sup_tensorObj (hF : 𝒥.formallySupported F)
    (hG : 𝒦.formallySupported G) : (𝒥 ⊔ 𝒦).formallySupported (F ⊗ G) :=
  formallySupported_sup.ge _ ⟨formallySupported_tensorObj_left hF G,
    formallySupported_tensorObj_right F hG⟩

/-! ### Inverse and direct images -/

/-- The annihilator of a module `F` on `Y` extends into the annihilator of its inverse image along
`f : X ⟶ Y`. -/
theorem extension_annihilator_le (f : X ⟶ Y) (F : Y.Modules) :
    IdealSheafData.extension (SheafOfModules.annihilator (R := Y.sheaf) F) f ≤
      SheafOfModules.annihilator (R := X.sheaf) ((Modules.pullback f).obj F) :=
  extension_le_iff.mpr fun _ _ hs ↦ SheafOfModules.app_mem_annihilator_sections_pullback
    (R := Y.sheaf) (S := X.sheaf) (toRingCatSheafHom f) hs

/-- The kernel of `f : X ⟶ Y` kills every direct image along `f`. -/
theorem ker_le_annihilator_pushforward (f : X ⟶ Y) (G : X.Modules) :
    ker f ≤ SheafOfModules.annihilator (R := Y.sheaf) ((Modules.pushforward f).obj G) :=
  (le_iff_sections (R := Y.sheaf)).mpr fun U s hs ↦
    SheafOfModules.mem_annihilator_sections_pushforward (R := Y.sheaf) (S := X.sheaf)
      (toRingCatSheafHom f) <| by
        have h : (toRingCatSheafHom f).hom.app U s = 0 := by
          rw [toRingCatSheafHom_hom_app]
          exact (mem_ker_sections_iff f).mp hs
        rw [h]
        exact zero_mem _

/-- The inverse image along `f : X ⟶ Y` of a module formally supported on the closed formal
subscheme `V(𝒥)` of `Y` is formally supported on its inverse image `V(𝒥 · 𝒪_X)`. No flatness of
`f` is needed. -/
theorem formallySupported_extension_pullback {𝒥 : Y.IdealSheafData} {F : Y.Modules}
    (hF : 𝒥.formallySupported F) (f : X ⟶ Y) :
    (𝒥.extension f).formallySupported ((Modules.pullback f).obj F) :=
  formallySupported_iff.mpr fun x ↦ by
    obtain ⟨U, hxU, n, hn⟩ := formallySupported_iff.mp hF (f.hom.base x)
    refine ⟨(Opens.map f.hom.base).obj U, hxU, n, ?_⟩
    rw [← extension_ofOpen, ← extension_pow, ← extension_mul]
    exact (extension_mono hn f).trans (extension_annihilator_le f F)

/-- If every module formally supported on the closed formal subscheme `V(𝒥)` of `Y` is formally
supported on `V(𝒦)`, then the same holds for their inverse images along `f : X ⟶ Y`. -/
theorem formallySupported_extension_mono {𝒥 𝒦 : Y.IdealSheafData}
    (h : 𝒥.formallySupported ≤ 𝒦.formallySupported) (f : X ⟶ Y) :
    (𝒥.extension f).formallySupported ≤ (𝒦.extension f).formallySupported :=
  formallySupported_le_of_forall_exists_pow_le fun x ↦ by
    -- a power of `𝒦` kills `𝒪_Y ⧸ 𝒥` near `f x`, so it lies in `𝒥`
    have h𝒥 := formallySupported_cokernel_pow_ι 𝒥 1
    rw [pow_one] at h𝒥
    obtain ⟨U, hxU, n, hn⟩ := formallySupported_iff.mp (h _ h𝒥) (f.hom.base x)
    rw [SheafOfModules.annihilator_cokernel_ι (R := Y.sheaf)] at hn
    refine ⟨(Opens.map f.hom.base).obj U, hxU, n, (ofOpen_mul_le_iff (R := X.sheaf) _ _ _).mp ?_⟩
    rw [← extension_ofOpen, ← extension_pow, ← extension_mul]
    exact extension_mono hn f

/-- Let `Z ⊆ X ⊆ Y` and `Z' ⊆ X' ⊆ Y'` be closed formal subschemes, and `g : Y' ⟶ Y` a morphism
which restricts to `g' : X' ⟶ X`. If modules formally supported on the inverse image of `Z` along
`g` are formally supported on `Z'`, then the same holds for the inverse image of `Z` along `g'`. Of
the inclusions, only `X' ⟶ Y'` has to be a closed immersion. -/
theorem formallySupported_extension_ker_le_of_comp_eq {X' Y' Z Z' : FormalScheme.{u}} {f : Z ⟶ X}
    {i : X ⟶ Y} {k : Z ⟶ Y} {f' : Z' ⟶ X'} {i' : X' ⟶ Y'} {k' : Z' ⟶ Y'} {g : Y' ⟶ Y}
    {g' : X' ⟶ X} [LocallyRingedSpace.IsClosedImmersion i'.hom] (h : i' ≫ g = g' ≫ i)
    (hk : f ≫ i = k) (hk' : f' ≫ i' = k')
    (hg : ((ker k).extension g).formallySupported ≤ (ker k').formallySupported) :
    ((ker f).extension g').formallySupported ≤ (ker f').formallySupported := by
  subst hk hk'
  have hi : (ker (f ≫ i)).extension i ≤ ker f :=
    (gc_extension_contraction i).l_le (contraction_ker f i).ge
  refine (formallySupported_anti (extension_mono hi g')).trans ?_
  rw [← extension_ker_comp f' i', ← extension_comp, ← h, extension_comp]
  exact formallySupported_extension_mono hg i'

/-- If direct image along `f : X ⟶ Y` is faithful, for instance if `f` is a closed immersion, and
the direct image of `G` is formally supported on the closed formal subscheme `V(𝒥)` of `Y`, then `G`
is formally supported on the inverse image `V(𝒥 · 𝒪_X)`. -/
theorem formallySupported_extension_of_pushforward {𝒥 : Y.IdealSheafData} (f : X ⟶ Y)
    [(Modules.pushforward f).Faithful] {G : X.Modules}
    (h : 𝒥.formallySupported ((Modules.pushforward f).obj G)) :
    (𝒥.extension f).formallySupported G :=
  (𝒥.extension f).formallySupported.prop_of_epi
    ((Modules.pullbackPushforwardAdjunction f).counit.app G)
    (formallySupported_extension_pullback h f)

/-- Direct images along a morphism `f : X ⟶ Y` whose kernel contains a power of `𝒥`, for instance
the inclusion of the closed formal subscheme `V(𝒥 ^ n)`, are formally supported on `V(𝒥)`. -/
theorem formallySupported_pushforward_of_pow_le_ker {𝒥 : Y.IdealSheafData} {f : X ⟶ Y} {n : ℕ}
    (h : 𝒥 ^ n ≤ ker f) (G : X.Modules) :
    𝒥.formallySupported ((Modules.pushforward f).obj G) :=
  formallySupported_of_pow_le_annihilator (h.trans (ker_le_annihilator_pushforward f G))

end TauCeti.FormalScheme.IdealSheafData
