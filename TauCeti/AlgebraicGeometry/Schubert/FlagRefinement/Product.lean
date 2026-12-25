/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.BundleGaps
public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.ChartProduct
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Family
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Flag refinements as a product of flag bundles

Given a family of flags over a scheme `T`, choose further steps in each gap between
consecutive kernels `U ≤ V`, including zero and the whole bundle at the ends. These
choices are independent. A new kernel of corank `r` between `U` and `V` gives one
of corank `r - corank V` in `V / U`. For instance, completing a rank-six flag with
subbundles of ranks two and four amounts to choosing a line quotient of each of
three rank-two bundles over `T`.

* `Scheme.Hom.intermediateFlagBundleSectionIso` passes from intermediate flags over
  the given family to intermediate flags over its associated section.
* For a finite locally free sheaf `E` of constant rank along the family,
  `E.flagFamilyGapBundle` is the successive quotient on `T`. Its rank is the
  corank of `U` minus that of `V` by `rank_flagFamilyGapBundle`. It is the last term of
  the exact sequence `E.flagFamilyGapShortComplex`. The isomorphism
  `E.flagFamilyGapIso` identifies refinements in one gap with flags of this bundle.
  The inverse inserts the selected steps in the pullback bundle and maps the
  resulting flag back to the original bundle. For both comparisons, projecting
  to any step or subflag commutes with passage back to the original bundle.
* `E.pullbackFlagBundleForgetIsoPi` identifies all refinements with the product of
  these flag bundles over `T`. Its projection to each factor first forgets the
  other insertions, then passes to the quotient. `E.flagBundleForgetIsoPi` gives
  the corresponding product over the universal retained flag. For both products, a step
  of an assembled refinement in gap `t`, or at a retained position, is the step of the
  intermediate flag inserted from factor `t`.

For the product, the retained positions are strictly increasing. Quotient ranks are
weakly decreasing and need an upper bound only at the retained positions. Both lists
may be empty. The intermediate comparison itself works for any quasi-coherent sheaf.

## Sources

For complete refinements see J.-P. Jouanolou, SGA 5, Exposé VII, §5, (5.1), and
J. Weyman, *Cohomology of Vector Bundles and Syzygies* (2003), proof of Theorem 4.1.8.
Compare Q. Jiang, *Derived Grassmannians and derived Schur functors*, arXiv:2212.10488v3,
Corollaries 4.34–4.35. Here the schemes are ordinary and quotient ranks appear in
reverse order, so the kernels increase.

Adapted from `Grassmannians.Refinement.FamilyProduct` in Richard Eager's unpublished
Lean formalization of Grassmannians. The intermediate comparison and its
projection formulas extend `Scheme.Hom.flagBundleSectionIso` and its formulas in
`TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Family`.
The product isomorphism and its forward projection formula follow
`TauCeti.locallyConstantIntDualIsoPi` and
`TauCeti.locallyConstantIntDualIsoPi_hom_π` in `TauCeti.Condensed.Solid.Free`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

noncomputable section

universe u

variable {X T : Scheme.{u}} {N n m : ℕ} {e : Fin m → Fin n} {q : Fin n → ℕ}

namespace AlgebraicGeometry.Scheme.Hom

variable {M : X.Modules} [M.IsQuasicoherent] (g : T ⟶ X)
  (F : T ⟶ M.flagBundle (q ∘ e)) (w : F ≫ M.flagBundleToBase (q ∘ e) = g)
  (d : TauCeti.IntermediateSteps e)

-- Transport the isomorphism and its projection law together. Otherwise changing the
-- intermediate rank list also changes the domain of the pullback projection.
private def intermediateFlagBundleSectionIsoData :
    let a := (M.intermediateFlagBundle q d).hom
    let b := (((Modules.pullback g).obj M).intermediateFlagBundle q d).hom
    { i : (Over.pullback F).obj (Over.mk a) ≅
        (Over.pullback (g.flagBundleSection F w)).obj (Over.mk b) //
      i.inv.left ≫ pullback.fst a F =
        pullback.fst b (g.flagBundleSection F w) ≫
          g.pullbackFlagBundleHom M (q ∘ d.entries) } := by
  obtain ⟨l, k, r, hk, hr, rfl⟩ := d
  -- Normalizing both structure maps together removes their rank transports.
  -- The lists `q ∘ (k ∘ r)` and `(q ∘ k) ∘ r` agree by definition of composition.
  have h {Y : Scheme.{u}} (L : Y.Modules) [L.IsQuasicoherent] :
      (L.intermediateFlagBundle q ⟨l, k, r, hk, hr, rfl⟩).hom =
        L.flagBundleForget (q ∘ k) hr := by
    simp only [Modules.intermediateFlagBundle, Over.mk_hom, eqToHom_refl, Category.comp_id]
  rw [h M, h ((Modules.pullback g).obj M)]
  exact ⟨g.flagBundleSectionIso (q := q ∘ k) hr F w,
    g.flagBundleSectionIso_inv_left_fst (q := q ∘ k) hr F w⟩

/-- Refining a family along an intermediate list gives the same scheme over `T`
as refining the associated section of the pullback bundle. -/
def intermediateFlagBundleSectionIso :
    (Over.pullback F).obj (M.intermediateFlagBundle q d) ≅
      (Over.pullback (g.flagBundleSection F w)).obj
        (((Modules.pullback g).obj M).intermediateFlagBundle q d) :=
  -- The intermediate bundle is defined as `Over.mk` of the indicated structure map.
  (g.intermediateFlagBundleSectionIsoData F w d).val

/-- The inverse sends an intermediate flag on the pullback bundle to its image
under the base-change comparison. -/
@[reassoc (attr := simp↓)]
theorem intermediateFlagBundleSectionIso_inv_left_fst :
    (g.intermediateFlagBundleSectionIso F w d).inv.left ≫
        pullback.fst (M.intermediateFlagBundle q d).hom F =
      pullback.fst (((Modules.pullback g).obj M).intermediateFlagBundle q d).hom
        (g.flagBundleSection F w) ≫ g.pullbackFlagBundleHom M (q ∘ d.entries) :=
  (g.intermediateFlagBundleSectionIsoData F w d).property

/-- Passing to the section and then comparing intermediate flags gives back the original
intermediate flag. -/
@[reassoc (attr := simp↓)]
theorem intermediateFlagBundleSectionIso_hom_left_fst_pullbackFlagBundleHom :
    (g.intermediateFlagBundleSectionIso F w d).hom.left ≫
      pullback.fst (((Modules.pullback g).obj M).intermediateFlagBundle q d).hom
        (g.flagBundleSection F w) ≫ g.pullbackFlagBundleHom M (q ∘ d.entries) =
      pullback.fst (M.intermediateFlagBundle q d).hom F := by
  rw [← intermediateFlagBundleSectionIso_inv_left_fst, Over.hom_left_inv_left_assoc]

/-- Comparing the image of a single step in the refinement of the section recovers
the corresponding step of the intermediate flag. -/
@[reassoc (attr := simp↓)]
theorem intermediateFlagBundleSectionIso_hom_left_fst_flagBundleπ_pullbackGrassmannianHom
    (i : Fin d.length) :
    (g.intermediateFlagBundleSectionIso F w d).hom.left ≫
        pullback.fst (((Modules.pullback g).obj M).intermediateFlagBundle q d).hom
          (g.flagBundleSection F w) ≫
          ((Modules.pullback g).obj M).flagBundleπ (q ∘ d.entries) i ≫
            g.pullbackGrassmannianHom M ((q ∘ d.entries) i) =
      pullback.fst (M.intermediateFlagBundle q d).hom F ≫ M.flagBundleπ (q ∘ d.entries) i := by
  rw [← pullbackFlagBundleHom_flagBundleπ,
    intermediateFlagBundleSectionIso_hom_left_fst_pullbackFlagBundleHom_assoc]

/-- Restricting the refinement of the section along a monotone index map and comparing
flag bundles recovers the corresponding subflag of the intermediate flag. -/
@[reassoc (attr := simp↓)]
theorem intermediateFlagBundleSectionIso_hom_left_fst_flagBundleForget_pullbackFlagBundleHom
    {l : ℕ} {a : Fin l → Fin d.length} (ha : Monotone a) :
    (g.intermediateFlagBundleSectionIso F w d).hom.left ≫
        pullback.fst (((Modules.pullback g).obj M).intermediateFlagBundle q d).hom
          (g.flagBundleSection F w) ≫
          ((Modules.pullback g).obj M).flagBundleForget (q ∘ d.entries) ha ≫
            g.pullbackFlagBundleHom M ((q ∘ d.entries) ∘ a) =
      pullback.fst (M.intermediateFlagBundle q d).hom F ≫
        M.flagBundleForget (q ∘ d.entries) ha := by
  rw [← pullbackFlagBundleHom_flagBundleForget,
    intermediateFlagBundleSectionIso_hom_left_fst_pullbackFlagBundleHom_assoc]

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable (E : FiniteLocallyFreeSheaf X)

section Gap

variable {p : Fin m → ℕ} (F : T ⟶ E.obj.flagBundle p)
  (hE : ∀ x : T, E.rank ((F ≫ E.obj.flagBundleToBase p) x) = N)
  (hp : Antitone p) (hb : ∀ i, p i ≤ N)

/-- The successive quotient of the family in gap `t`, including both outside gaps.
Its rank is the difference of the bounding coranks by `rank_flagFamilyGapBundle`. -/
abbrev flagFamilyGapBundle (t : Fin (m + 1)) : FiniteLocallyFreeSheaf T :=
  let g := F ≫ E.obj.flagBundleToBase p
  -- The underlying module of `pullbackFixedRank` is the module pullback used by
  -- `g.flagBundleSection`, so the section lives directly on the bundle below.
  let G := pullbackFixedRank g E hE
  G.obj.flagGapBundle (FixedRank.rank_apply G)
    (g.flagBundleSection F rfl) (g.flagBundleSection_toBase F rfl) hp hb t

/-- The rank of a family gap is the difference of the bounding coranks, taking
`N` at the left endpoint and zero at the right endpoint. -/
@[simp] theorem rank_flagFamilyGapBundle (t : Fin (m + 1)) (x : T) :
    (E.flagFamilyGapBundle F hE hp hb t).rank x =
      Fin.cons (α := fun _ ↦ ℕ) N p t - Fin.snoc (α := fun _ ↦ ℕ) p 0 t := by
  simp only [flagFamilyGapBundle, flagGapBundle, Scheme.Modules.rank_flagIntervalBundle]

/-- The sequence `U ⟶ V ⟶ V / U` on `T` for the kernels on either side of gap `t` of the family
`F`. Its last term is `E.flagFamilyGapBundle F hE hp hb t`. -/
abbrev flagFamilyGapShortComplex (t : Fin (m + 1)) : ShortComplex T.Modules :=
  let g := F ≫ E.obj.flagBundleToBase p
  let G := pullbackFixedRank g E hE
  G.obj.flagGapShortComplex (FixedRank.rank_apply G) (g.flagBundleSection F rfl)
    (g.flagBundleSection_toBase F rfl) hp hb t

/-- The sequence `0 ⟶ U ⟶ V ⟶ V / U ⟶ 0` of a gap of the family is exact. -/
theorem shortExact_flagFamilyGapShortComplex (t : Fin (m + 1)) :
    (E.flagFamilyGapShortComplex F hE hp hb t).ShortExact :=
  shortExact_flagGapShortComplex ..

end Gap

section Family

variable (F : T ⟶ E.obj.flagBundle (q ∘ e))
  (hE : ∀ x : T, E.rank ((F ≫ E.obj.flagBundleToBase (q ∘ e)) x) = N)
  (he : StrictMono e) (hq : Antitone q) (hb : ∀ i, q (e i) ≤ N)

section Factor

variable (s : Finset (Fin n)) (t : Fin (m + 1))

local notation "g" => F ≫ E.obj.flagBundleToBase (q ∘ e)
local notation "G" => pullbackFixedRank (g) E hE
local notation "d" => he.gapSteps s t

/-- Inserting the steps of `s` in gap `t` of the family amounts to choosing a flag of
the corresponding quotient on `T`. Take `s = Finset.univ` to fill the whole gap. -/
def flagFamilyGapIso :
    (Over.pullback F).obj (E.obj.intermediateFlagBundle q d) ≅
      Over.mk ((E.flagFamilyGapBundle F hE (hq.comp_monotone he.monotone) hb t).obj.flagBundleToBase
        (he.gapRanks s t q)) :=
  (g).intermediateFlagBundleSectionIso F rfl d ≪≫
    (G).obj.flagGapIso (FixedRank.rank_apply G)
      ((g).flagBundleSection F rfl) ((g).flagBundleSection_toBase F rfl) he hq hb s t

/-- The family comparison is the composite of passage to the associated section
and the one-gap comparison of that section. -/
theorem flagFamilyGapIso_def :
    E.flagFamilyGapIso F hE he hq hb s t =
      (g).intermediateFlagBundleSectionIso F rfl d ≪≫
        (G).obj.flagGapIso (FixedRank.rank_apply G)
          ((g).flagBundleSection F rfl) ((g).flagBundleSection_toBase F rfl) he hq hb s t :=
  (rfl)

local notation "liftFlag" => flagGapLift (ObjectProperty.FullSubcategory.obj G)
  (FixedRank.rank_apply G) (Scheme.Hom.flagBundleSection (g) F rfl)
  (Scheme.Hom.flagBundleSection_toBase (g) F rfl) he hq hb s t

/-- The inverse inserts the chosen flag into the pullback bundle and takes the
resulting flag back to the original bundle. -/
@[simp↓]
theorem flagFamilyGapIso_inv_left_fst :
    (E.flagFamilyGapIso F hE he hq hb s t).inv.left ≫
        pullback.fst (E.obj.intermediateFlagBundle q d).hom F =
      liftFlag ≫ (g).pullbackFlagBundleHom E.obj (q ∘ (d).entries) := by
  rw [flagFamilyGapIso_def]
  -- The section has values in the module pullback. Expose this underlying module
  -- also in the domain of the inverse before rewriting the composite.
  unfold flagFamilyGapBundle pullbackFixedRank
  simp only [Iso.trans_inv, Over.comp_left, Category.assoc,
    Scheme.Hom.intermediateFlagBundleSectionIso_inv_left_fst]
  rw [flagGapIso_inv_left_fst_assoc]

/-- Reinserting the flag of the successive quotient recovers the intermediate flag. -/
@[simp↓]
theorem flagFamilyGapIso_hom_left_flagGapLift_pullbackFlagBundleHom :
    (E.flagFamilyGapIso F hE he hq hb s t).hom.left ≫
        liftFlag ≫ (g).pullbackFlagBundleHom E.obj (q ∘ (d).entries) =
      pullback.fst (E.obj.intermediateFlagBundle q d).hom F := by
  rw [← flagFamilyGapIso_inv_left_fst, Over.hom_left_inv_left_assoc]

-- The fixed-rank wrapper prevents `reassoc` from moving the final arrow past
-- `flagGapLift`. State the right-associated rules explicitly, including after
-- projection to one step or a subflag. Give the general inverse rule lower priority
-- so it does not hide those projections behind the fixed-rank wrapper.
variable {Z : Scheme.{u}}

/-- The inverse insertion formula after postcomposition by an arbitrary map. -/
@[simp↓ low]
theorem flagFamilyGapIso_inv_left_fst_assoc (k : E.obj.flagBundle (q ∘ (d).entries) ⟶ Z) :
    (E.flagFamilyGapIso F hE he hq hb s t).inv.left ≫
        pullback.fst (E.obj.intermediateFlagBundle q d).hom F ≫ k =
      liftFlag ≫ (g).pullbackFlagBundleHom E.obj (q ∘ (d).entries) ≫ k := by
  rw [← Category.assoc, flagFamilyGapIso_inv_left_fst]
  unfold flagFamilyGapBundle pullbackFixedRank
  rw [Category.assoc]

/-- Reinsertion preserves every map out of the intermediate flag bundle. -/
@[simp↓]
theorem flagFamilyGapIso_hom_left_flagGapLift_pullbackFlagBundleHom_assoc
    (k : E.obj.flagBundle (q ∘ (d).entries) ⟶ Z) :
    (E.flagFamilyGapIso F hE he hq hb s t).hom.left ≫
        liftFlag ≫ (g).pullbackFlagBundleHom E.obj (q ∘ (d).entries) ≫ k =
      pullback.fst (E.obj.intermediateFlagBundle q d).hom F ≫ k := by
  rw [← flagFamilyGapIso_inv_left_fst_assoc, Over.hom_left_inv_left_assoc]

-- In each inverse formula, expose the module pullback so that the base-change
-- square for a projection or a forgetful map applies to the output of the lift.
/-- Step `i` of the inverse is the image of step `i` of the inserted flag under the
Grassmannian comparison. -/
@[simp↓]
theorem flagFamilyGapIso_inv_left_fst_flagBundleπ
    (i : Fin (d).length) :
    (E.flagFamilyGapIso F hE he hq hb s t).inv.left ≫
        pullback.fst (E.obj.intermediateFlagBundle q d).hom F ≫
          E.obj.flagBundleπ (q ∘ (d).entries) i =
      liftFlag ≫ ((Scheme.Modules.pullback (g)).obj E.obj).flagBundleπ (q ∘ (d).entries) i ≫
        (g).pullbackGrassmannianHom E.obj ((q ∘ (d).entries) i) := by
  rw [flagFamilyGapIso_inv_left_fst_assoc]
  unfold flagFamilyGapBundle pullbackFixedRank
  rw [Scheme.Hom.pullbackFlagBundleHom_flagBundleπ]

/-- Reinsertion recovers step `i` of the intermediate flag. -/
@[simp↓]
theorem flagFamilyGapIso_hom_left_flagGapLift_flagBundleπ_pullbackGrassmannianHom
    (i : Fin (d).length) :
    (E.flagFamilyGapIso F hE he hq hb s t).hom.left ≫ liftFlag ≫
        ((Scheme.Modules.pullback (g)).obj E.obj).flagBundleπ (q ∘ (d).entries) i ≫
          (g).pullbackGrassmannianHom E.obj ((q ∘ (d).entries) i) =
      pullback.fst (E.obj.intermediateFlagBundle q d).hom F ≫
        E.obj.flagBundleπ (q ∘ (d).entries) i := by
  rw [← flagFamilyGapIso_inv_left_fst_flagBundleπ, Over.hom_left_inv_left_assoc]

/-- Maps out of the Grassmannian evaluate on the inverse by comparing step `i` of
the inserted flag. -/
@[simp↓]
theorem flagFamilyGapIso_inv_left_fst_flagBundleπ_assoc
    (i : Fin (d).length)
    (k : E.obj.grassmannian ((q ∘ (d).entries) i) ⟶ Z) :
    (E.flagFamilyGapIso F hE he hq hb s t).inv.left ≫
        pullback.fst (E.obj.intermediateFlagBundle q d).hom F ≫
          E.obj.flagBundleπ (q ∘ (d).entries) i ≫ k =
      liftFlag ≫ ((Scheme.Modules.pullback (g)).obj E.obj).flagBundleπ (q ∘ (d).entries) i ≫
        (g).pullbackGrassmannianHom E.obj ((q ∘ (d).entries) i) ≫ k := by
  rw [flagFamilyGapIso_inv_left_fst_assoc]
  unfold flagFamilyGapBundle pullbackFixedRank
  rw [Scheme.Hom.pullbackFlagBundleHom_flagBundleπ_assoc]

/-- Reinsertion recovers step `i` of the intermediate flag
after postcomposition. -/
@[simp↓]
theorem flagFamilyGapIso_hom_left_flagGapLift_flagBundleπ_pullbackGrassmannianHom_assoc
    (i : Fin (d).length)
    (k : E.obj.grassmannian ((q ∘ (d).entries) i) ⟶ Z) :
    (E.flagFamilyGapIso F hE he hq hb s t).hom.left ≫ liftFlag ≫
        ((Scheme.Modules.pullback (g)).obj E.obj).flagBundleπ (q ∘ (d).entries) i ≫
          (g).pullbackGrassmannianHom E.obj ((q ∘ (d).entries) i) ≫ k =
      pullback.fst (E.obj.intermediateFlagBundle q d).hom F ≫
        E.obj.flagBundleπ (q ∘ (d).entries) i ≫ k := by
  rw [← flagFamilyGapIso_inv_left_fst_flagBundleπ_assoc, Over.hom_left_inv_left_assoc]

/-- The subflag of the inverse indexed by `a` is the image of the corresponding
subflag of the inserted flag under the flag bundle comparison. -/
@[simp↓]
theorem flagFamilyGapIso_inv_left_fst_flagBundleForget
    {l : ℕ} {a : Fin l → Fin (d).length} (ha : Monotone a) :
    (E.flagFamilyGapIso F hE he hq hb s t).inv.left ≫
        pullback.fst (E.obj.intermediateFlagBundle q d).hom F ≫
          E.obj.flagBundleForget (q ∘ (d).entries) ha =
      liftFlag ≫ ((Scheme.Modules.pullback (g)).obj E.obj).flagBundleForget (q ∘ (d).entries) ha ≫
        (g).pullbackFlagBundleHom E.obj ((q ∘ (d).entries) ∘ a) := by
  rw [flagFamilyGapIso_inv_left_fst_assoc]
  unfold flagFamilyGapBundle pullbackFixedRank
  rw [Scheme.Hom.pullbackFlagBundleHom_flagBundleForget]

/-- Reinsertion recovers the subflag indexed by `a` of the intermediate flag. -/
@[simp↓]
theorem flagFamilyGapIso_hom_left_flagGapLift_flagBundleForget_pullbackFlagBundleHom
    {l : ℕ} {a : Fin l → Fin (d).length} (ha : Monotone a) :
    (E.flagFamilyGapIso F hE he hq hb s t).hom.left ≫ liftFlag ≫
        ((Scheme.Modules.pullback (g)).obj E.obj).flagBundleForget (q ∘ (d).entries) ha ≫
          (g).pullbackFlagBundleHom E.obj ((q ∘ (d).entries) ∘ a) =
      pullback.fst (E.obj.intermediateFlagBundle q d).hom F ≫
        E.obj.flagBundleForget (q ∘ (d).entries) ha := by
  rw [← flagFamilyGapIso_inv_left_fst_flagBundleForget, Over.hom_left_inv_left_assoc]

/-- Maps out of the smaller flag bundle evaluate on the inverse by comparing the
subflag of the inserted flag indexed by `a`. -/
@[simp↓]
theorem flagFamilyGapIso_inv_left_fst_flagBundleForget_assoc
    {l : ℕ} {a : Fin l → Fin (d).length} (ha : Monotone a)
    (k : E.obj.flagBundle ((q ∘ (d).entries) ∘ a) ⟶ Z) :
    (E.flagFamilyGapIso F hE he hq hb s t).inv.left ≫
        pullback.fst (E.obj.intermediateFlagBundle q d).hom F ≫
          E.obj.flagBundleForget (q ∘ (d).entries) ha ≫ k =
      liftFlag ≫ ((Scheme.Modules.pullback (g)).obj E.obj).flagBundleForget (q ∘ (d).entries) ha ≫
        (g).pullbackFlagBundleHom E.obj ((q ∘ (d).entries) ∘ a) ≫ k := by
  rw [flagFamilyGapIso_inv_left_fst_assoc]
  unfold flagFamilyGapBundle pullbackFixedRank
  rw [Scheme.Hom.pullbackFlagBundleHom_flagBundleForget_assoc]

/-- Reinsertion recovers the subflag indexed by `a` of the intermediate flag
after postcomposition. -/
@[simp↓]
theorem flagFamilyGapIso_hom_left_flagGapLift_flagBundleForget_pullbackFlagBundleHom_assoc
    {l : ℕ} {a : Fin l → Fin (d).length} (ha : Monotone a)
    (k : E.obj.flagBundle ((q ∘ (d).entries) ∘ a) ⟶ Z) :
    (E.flagFamilyGapIso F hE he hq hb s t).hom.left ≫ liftFlag ≫
        ((Scheme.Modules.pullback (g)).obj E.obj).flagBundleForget (q ∘ (d).entries) ha ≫
          (g).pullbackFlagBundleHom E.obj ((q ∘ (d).entries) ∘ a) ≫ k =
      pullback.fst (E.obj.intermediateFlagBundle q d).hom F ≫
        E.obj.flagBundleForget (q ∘ (d).entries) ha ≫ k := by
  rw [← flagFamilyGapIso_inv_left_fst_flagBundleForget_assoc, Over.hom_left_inv_left_assoc]

end Factor

/-- **Refinement over a family.** The pullback of the forgetful morphism along `F` is
the product over `T` of the flag bundles of its successive quotients. -/
def pullbackFlagBundleForgetIsoPi :
    (Over.pullback F).obj (Over.mk (E.obj.flagBundleForget q he.monotone)) ≅
      ∏ᶜ fun t ↦ Over.mk
        ((E.flagFamilyGapBundle F hE (hq.comp_monotone he.monotone) hb t).obj.flagBundleToBase
          (he.gapRanks Finset.univ t q)) :=
  (isLimitFanMkObjOfIsLimit (Over.pullback F) _ _
    (E.obj.flagBundleRefinementFanIsLimit q he)).conePointUniqueUpToIso (limit.isLimit _) ≪≫
    Pi.mapIso (E.flagFamilyGapIso F hE he hq hb Finset.univ)

/-- Projecting to gap `t` forgets the insertions in every other gap and identifies the
resulting intermediate flag with a flag of the successive quotient. -/
@[reassoc (attr := simp)]
theorem pullbackFlagBundleForgetIsoPi_hom_π (t : Fin (m + 1)) :
    (E.pullbackFlagBundleForgetIsoPi F hE he hq hb).hom ≫ Pi.π _ t =
      (Over.pullback F).map (E.obj.intermediateFlagBundleProjection q (he.gapSteps Finset.univ t)) ≫
        (E.flagFamilyGapIso F hE he hq hb Finset.univ t).hom := by
  simp only [pullbackFlagBundleForgetIsoPi, Iso.trans_hom, Category.assoc, Pi.mapIso_hom_π]
  exact (isLimitFanMkObjOfIsLimit (Over.pullback F) _ _
    (E.obj.flagBundleRefinementFanIsLimit q he)).conePointUniqueUpToIso_hom_comp_assoc
      (limit.isLimit _) ⟨t⟩ _

/-- Restricting an assembled refinement to gap `t` recovers its intermediate flag. -/
@[reassoc (attr := simp)]
theorem pullbackFlagBundleForgetIsoPi_inv_map_intermediateFlagBundleProjection (t : Fin (m + 1)) :
    (E.pullbackFlagBundleForgetIsoPi F hE he hq hb).inv ≫
      (Over.pullback F).map (E.obj.intermediateFlagBundleProjection q (he.gapSteps Finset.univ t)) =
      Pi.π _ t ≫ (E.flagFamilyGapIso F hE he hq hb Finset.univ t).inv := by
  simp [Iso.inv_comp_eq]

/-- To compute an assembled refinement at entry `j` of the intermediate list for gap `t`, insert
the flag chosen in that gap into the family and take step `j`. -/
@[reassoc (attr := simp)]
theorem pullbackFlagBundleForgetIsoPi_inv_left_fst_flagBundleπ (t : Fin (m + 1))
    (j : Fin (he.gapSteps Finset.univ t).length) :
    (E.pullbackFlagBundleForgetIsoPi F hE he hq hb).inv.left ≫
        pullback.fst (E.obj.flagBundleForget q he.monotone) F ≫
          E.obj.flagBundleπ q ((he.gapSteps Finset.univ t).entries j) =
      (Pi.π (C := Over T) _ t).left ≫ (E.flagFamilyGapIso F hE he hq hb Finset.univ t).inv.left ≫
        pullback.fst (E.obj.intermediateFlagBundle q (he.gapSteps Finset.univ t)).hom F ≫
          E.obj.flagBundleπ (q ∘ (he.gapSteps Finset.univ t).entries) j := by
  rw [← Over.comp_left_assoc,
    ← pullbackFlagBundleForgetIsoPi_inv_map_intermediateFlagBundleProjection, Over.comp_left_assoc]
  simp

end Family

variable (hE : ∀ y : E.obj.flagBundle (q ∘ e), E.rank (E.obj.flagBundleToBase (q ∘ e) y) = N)
  (he : StrictMono e) (hq : Antitone q) (hb : ∀ i, q (e i) ≤ N)

/-- **Universal refinement.** The forgetful morphism is the product of flag bundles of
the successive quotients on the retained flag bundle itself. The rank is prescribed
only over points admitting a retained flag. -/
def flagBundleForgetIsoPi :
    Over.mk (E.obj.flagBundleForget q he.monotone) ≅
      ∏ᶜ fun t ↦ Over.mk
        ((E.flagFamilyGapBundle (𝟙 _) (by rwa [Category.id_comp])
          (hq.comp_monotone he.monotone) hb t).obj.flagBundleToBase
            (he.gapRanks Finset.univ t q)) :=
  (Over.pullbackId.app _).symm ≪≫
    E.pullbackFlagBundleForgetIsoPi (𝟙 _) (by rwa [Category.id_comp]) he hq hb

/-- The universal projection keeps gap `t` and passes to its quotient over the identity family. -/
@[reassoc (attr := simp)]
theorem flagBundleForgetIsoPi_hom_π (t : Fin (m + 1)) :
    (E.flagBundleForgetIsoPi hE he hq hb).hom ≫ Pi.π _ t =
      E.obj.intermediateFlagBundleProjection q (he.gapSteps Finset.univ t) ≫
        Over.pullbackId.inv.app (E.obj.intermediateFlagBundle q (he.gapSteps Finset.univ t)) ≫
          (E.flagFamilyGapIso (𝟙 _) (by rwa [Category.id_comp]) he hq hb Finset.univ t).hom := by
  simp only [flagBundleForgetIsoPi, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc, pullbackFlagBundleForgetIsoPi_hom_π]
  simpa only [Functor.id_map] using (Over.pullbackId.inv.naturality_assoc _ _).symm

/-- Restricting a universal refinement assembled from a tuple of flags to gap `t`
recovers the corresponding intermediate flag. -/
@[reassoc (attr := simp)]
theorem flagBundleForgetIsoPi_inv_intermediateFlagBundleProjection (t : Fin (m + 1)) :
    (E.flagBundleForgetIsoPi hE he hq hb).inv ≫
        E.obj.intermediateFlagBundleProjection q (he.gapSteps Finset.univ t) =
      Pi.π _ t ≫ (E.flagFamilyGapIso (𝟙 _) (by rwa [Category.id_comp]) he hq hb Finset.univ t).inv ≫
        Over.pullbackId.hom.app (E.obj.intermediateFlagBundle q (he.gapSteps Finset.univ t)) := by
  simp only [Iso.inv_comp_eq, flagBundleForgetIsoPi_hom_π_assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_app, Functor.id_obj, Category.comp_id]

/-- To compute a universal refinement assembled from a tuple of flags at entry `j` of the
intermediate list for gap `t`, insert the flag chosen in that gap over the identity family and take
step `j`. -/
@[reassoc (attr := simp)]
theorem flagBundleForgetIsoPi_inv_left_flagBundleπ (t : Fin (m + 1))
    (j : Fin (he.gapSteps Finset.univ t).length) :
    (E.flagBundleForgetIsoPi hE he hq hb).inv.left ≫
        E.obj.flagBundleπ q ((he.gapSteps Finset.univ t).entries j) =
      (Pi.π (C := Over (E.obj.flagBundle (q ∘ e))) _ t).left ≫
        (E.flagFamilyGapIso (𝟙 _) (by rwa [Category.id_comp]) he hq hb Finset.univ t).inv.left ≫
        pullback.fst (E.obj.intermediateFlagBundle q (he.gapSteps Finset.univ t)).hom (𝟙 _) ≫
          E.obj.flagBundleπ (q ∘ (he.gapSteps Finset.univ t).entries) j := by
  rw [← pullbackFlagBundleForgetIsoPi_inv_left_fst_flagBundleπ]
  simp only [flagBundleForgetIsoPi, Iso.trans_inv, Over.comp_left, Category.assoc, Iso.symm_inv,
    Iso.app_hom, Over.pullbackId_hom_app_left]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

end
