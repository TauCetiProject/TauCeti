/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.Algebra.Module.ProjectiveLattice.Demazure
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Schubert.Bound
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import TauCeti.CategoryTheory.Subfunctor.Image
import TauCeti.CategoryTheory.Subfunctor.Pullback
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# The Demazure resolution of the bounded pieces of the Witt vector lattice functor

Let `p` be a prime and `μ : Fin n → ℕ`. This file constructs the Demazure resolution `D_μ` of
Bhatt and Scholze as a functor, with its map to the bounded piece `Gr_{≤μ}` of the functor of Witt
vector lattices of `GL_n`. A point of `D_μ` over a reduced ring `A` with `p = 0` is a lattice
`Λ ⊆ W(A)ⁿ` together with a Demazure filtration of type `μ` of `W(A)ⁿ ⧸ Λ` for the ideal `(p)`. In
terms of lattice chains, it is a chain of submodules of `W(A)[1/p]ⁿ`

`W(A)ⁿ = L 0 ⊇ L 1 ⊇ ⋯ ⊇ Λ`, with `p L i ⊆ L (i + 1)`,

whose quotients `L i ⧸ L (i + 1)` are finite projective over `W(A) ⧸ p` of ranks `#{j | i < μ j}`
and which reaches `Λ` at the largest part of `μ`
(`TauCeti.ProjectiveLattice.DemazureSublattice.step`). A ring map `A → A'` replaces each `L i` by
the `W(A')`-span of its image.

The map `D_μ → Gr_{≤μ}` forgets the filtration. It is surjective on the points over a perfect
field, so `Gr_{≤μ}` is its image in the sense of points: a lattice over a perfect ring lies in
`Gr_{≤μ}` exactly when it lifts to `D_μ` at every map to a perfect field. Over the open locus
`Gr_μ` of exact type the filtration must be the `p`-adic one, so the chain is
`L i = p ^ i W(A)ⁿ + Λ`, and on perfect rings the map is an isomorphism there. Over a reduced ring
that is not perfect it is still injective there
(`TauCeti.AffineGrassmannian.eq_of_lattice_eq_of_mem_schubertCellWittLatticeSubfunctor`), but
it need not be surjective, because the graded pieces of the `p`-adic filtration of `W(A)ⁿ ⧸ Λ` need
not be projective.

The points of `D_μ` over a fixed lattice `Λ` are the Demazure filtrations of `W(A)ⁿ ⧸ Λ`
(`TauCeti.ProjectiveLattice.DemazureSublattice.fiberEquiv`). For a fixed module `Q` over the Witt
vectors, the functor of Demazure filtrations of the base changes of `Q` is
`TauCeti.AffineGrassmannian.wittDemazureFunctor`. On perfect algebras, the fibre of `D_μ → Gr_{≤μ}`
over a point `Λ` of `Gr_{≤μ}(A)` is this functor for `Q = W(A)ⁿ ⧸ Λ`
(`TauCeti.AffineGrassmannian.isFiber_perfectAlgebraWittDemazureResolutionToSchubert`).

On the perfect algebras over a commutative ring, `D_μ` is a perfect scheme
(`TauCeti.AffineGrassmannian.isLocallyCorepresentable_perfectAlgebraWittDemazureResolution`). After
base change to a scheme over `Gr_{≤μ}` with `p = 0` in its residue fields, the map `D_μ → Gr_{≤μ}`
is given by a projective surjective morphism, up to perfection
(`exists_isProjective_surjective_isPullback_perfectAlgebraWittDemazureResolution`). The valuative
criterion for this map is
`TauCeti.AffineGrassmannian.existsUnique_wittDemazureResolutionToSchubert_app_eq`.

## Main definitions

* `TauCeti.AffineGrassmannian.wittDemazureResolution p n μ`: the functor `D_μ`.
* `TauCeti.AffineGrassmannian.wittDemazureResolutionToLattice p n μ`: the map to the functor of Witt
  vector lattices.
* `TauCeti.AffineGrassmannian.wittDemazureResolutionToSchubert p n μ`: the map to `Gr_{≤μ}`.
* `TauCeti.AffineGrassmannian.perfectAlgebraWittDemazureResolution p n μ k`: the restriction of
  `D_μ` to perfect `k`-algebras, for a commutative ring `k`.
* `TauCeti.AffineGrassmannian.perfectAlgebraWittDemazureResolutionToLattice p n μ k`: its map to the
  functor of Witt vector lattices.
* `TauCeti.AffineGrassmannian.perfectAlgebraWittDemazureResolutionToSchubert p n μ k`: its map to
  `Gr_{≤μ}`.

## Main results

* `TauCeti.AffineGrassmannian.wittDemazureResolutionToSchubert_app_surjective`: the map to `Gr_{≤μ}`
  is surjective over perfect fields.
* `TauCeti.AffineGrassmannian.mem_schubertWittLatticeSubfunctor_iff_forall_mem_range`: over a
  perfect ring, a lattice lies in `Gr_{≤μ}` exactly when it lifts to the resolution at every map to
  a perfect field.
* `TauCeti.AffineGrassmannian.lattice_mem_schubertCellWittLatticeSubfunctor_iff_forall_step_eq`: a
  point lies over `Gr_μ` exactly when its chain is `p ^ i W(A)ⁿ + Λ`.
* `TauCeti.AffineGrassmannian.eq_of_lattice_eq_of_mem_schubertCellWittLatticeSubfunctor`: the map is
  injective over `Gr_μ`, for every reduced ring `A` with `p = 0`.
* `TauCeti.AffineGrassmannian.isIso_whiskerLeft_fromPreimage_schubertCellWittLatticeSubfunctor`: on
  perfect rings, the map is an isomorphism over `Gr_μ`.
* `isIso_snd_perfectAlgebraWittDemazureResolution_of_mem_schubertCellWittLatticeSubfunctor`:
  on perfect `k`-algebras, its base change along every map of functors `Y ⟶ Gr_{≤μ}` with values in
  `Gr_μ` is an isomorphism.
* `TauCeti.AffineGrassmannian.perfectAlgebraWittDemazureResolutionToSchubert_ι`: on perfect
  `k`-algebras, the map to `Gr_{≤μ}` lifts the map to the functor of lattices.
* `TauCeti.AffineGrassmannian.awayNatCastBaseChange_lattice_eq_of_map_eq`: a map of perfect
  `k`-algebras acts on the lattice of a point by base change.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open CategoryTheory

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe v u

variable (p n : ℕ) [Fact p.Prime]

local notation "𝕎" => WittVector p

/-- **The Demazure resolution `D_μ` of the bounded piece `Gr_{≤μ}`**, as a functor. For
`μ : Fin n → ℕ`, a reduced ring `A` with `p = 0` goes to the lattices `Λ ⊆ W(A)ⁿ` equipped with a
Demazure filtration of type `μ` of `W(A)ⁿ ⧸ Λ` for the ideal `(p)`, and a ring map to base change.
An abbreviation so that the structure of its values is available. -/
noncomputable abbrev wittDemazureResolution (μ : Fin n → ℕ) :
    (isReducedFpAlgebra.{u} p).FullSubcategory ⥤ Type u where
  obj A := DemazureSublattice (Ideal.span {(p : 𝕎 A.obj)}) μ
    (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n))
  map f := ↾(DemazureSublattice.awayNatCastBaseChange (WittVector.map f.hom.hom)
    (awayNatCastBaseChange_standard _))
  -- Identities and composites of the category are those of the underlying ring maps by definition.
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Eq.trans ?_ x.awayNatCastBaseChange_id
    exact congr(DemazureSublattice.awayNatCastBaseChange $(WittVector.map_id A.obj) _ x)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Eq.trans ?_ (x.awayNatCastBaseChange_comp _ (awayNatCastBaseChange_standard _) _
      (awayNatCastBaseChange_standard _))
    exact congr(DemazureSublattice.awayNatCastBaseChange
      $(WittVector.map_comp f.hom.hom g.hom.hom) _ x)

variable {p n} {μ : Fin n → ℕ} {A A' : (isReducedFpAlgebra.{u} p).FullSubcategory}

/-- A ring map acts on the points of the Demazure resolution by base change along the induced map of
Witt vectors. -/
theorem wittDemazureResolution_map_apply (f : A ⟶ A') (x : (wittDemazureResolution p n μ).obj A) :
    (wittDemazureResolution p n μ).map f x = DemazureSublattice.awayNatCastBaseChange
      (WittVector.map f.hom.hom) (awayNatCastBaseChange_standard _) x :=
  (rfl)

variable (p n μ) in
/-- The natural map from the Demazure resolution to the functor of Witt vector lattices, which
forgets the filtration. -/
noncomputable def wittDemazureResolutionToLattice :
    wittDemazureResolution.{u} p n μ ⟶ wittLatticeFunctor p n where
  app _ := ↾DemazureSublattice.lattice
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    -- Both functors act on elements by base change along `W(f)`, by definition.
    exact x.lattice_awayNatCastBaseChange (WittVector.map f.hom.hom)
      (awayNatCastBaseChange_standard _)

@[simp]
theorem wittDemazureResolutionToLattice_app_apply (x : (wittDemazureResolution p n μ).obj A) :
    dsimp% (wittDemazureResolutionToLattice p n μ).app A x = x.lattice :=
  (rfl)

/-- The lattice underlying a point of the Demazure resolution lies in the bounded piece `Gr_{≤μ}`.
-/
theorem lattice_mem_schubertWittLatticeSubfunctor (x : (wittDemazureResolution p n μ).obj A) :
    x.lattice ∈ (schubertWittLatticeSubfunctor p n μ).obj A :=
  mem_schubertWittLatticeSubfunctor_of_demazureFiltration x.lattice_le x.filtration

variable (p n μ) in
/-- **The Demazure resolution `D_μ → Gr_{≤μ}`**, as a natural map of functors: it sends a lattice
with a Demazure filtration to the lattice. -/
noncomputable def wittDemazureResolutionToSchubert :
    wittDemazureResolution.{u} p n μ ⟶ (schubertWittLatticeSubfunctor p n μ).toFunctor :=
  Subfunctor.lift (wittDemazureResolutionToLattice p n μ) <| by
    rintro A _ ⟨x, rfl⟩
    rw [wittDemazureResolutionToLattice_app_apply]
    exact lattice_mem_schubertWittLatticeSubfunctor x

variable (p n μ) in
/-- The map `D_μ → Gr_{≤μ}` followed by the inclusion of `Gr_{≤μ}` is the natural map from `D_μ` to
the functor of Witt vector lattices. -/
@[reassoc (attr := simp)]
theorem wittDemazureResolutionToSchubert_ι :
    wittDemazureResolutionToSchubert.{u} p n μ ≫ (schubertWittLatticeSubfunctor p n μ).ι =
      wittDemazureResolutionToLattice p n μ :=
  Subfunctor.lift_ι _ _

@[simp]
theorem coe_wittDemazureResolutionToSchubert_app_apply (x : (wittDemazureResolution p n μ).obj A) :
    dsimp% ((wittDemazureResolutionToSchubert p n μ).app A x).val = x.lattice :=
  (rfl)

/-- **The Demazure resolution is surjective on perfect field points.** For a perfect field `k` of
characteristic `p`, every lattice in `Gr_{≤μ}(k)` carries a Demazure filtration of type `μ`. -/
theorem wittDemazureResolutionToSchubert_app_surjective {k : Type u} [Field k] [CharP k p]
    [PerfectRing k p] (hk : isReducedFpAlgebra p (CommRingCat.of k)) :
    Function.Surjective ((wittDemazureResolutionToSchubert p n μ).app ⟨CommRingCat.of k, hk⟩) := by
  rintro ⟨Λ, hΛ⟩
  obtain ⟨hle, ⟨F⟩⟩ := (mem_schubertWittLatticeSubfunctor_iff_nonempty_demazureFiltration hk).mp hΛ
  exact ⟨⟨Λ, hle, F⟩, Subtype.ext (coe_wittDemazureResolutionToSchubert_app_apply _)⟩

/-- **`Gr_{≤μ}` is the image of the Demazure resolution on perfect field points.** Over a perfect
ring `A`, a lattice lies in `Gr_{≤μ}` exactly when its base change to every perfect field over `A`
lifts to the Demazure resolution. -/
theorem mem_schubertWittLatticeSubfunctor_iff_forall_mem_range [PerfectRing A.obj p]
    {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        Λ.awayNatCastBaseChange (WittVector.map φ) ∈
          (Subfunctor.range (wittDemazureResolutionToLattice p n μ)).obj
            ⟨CommRingCat.of K, isReducedFpAlgebra_of_charP⟩ := by
  rw [mem_schubertWittLatticeSubfunctor_iff_forall_perfectField]
  refine forall₂_congr fun K _ ↦ forall₂_congr fun _ _ ↦ forall_congr' fun φ ↦ ?_
  rw [← mem_schubertWittLatticeSubfunctor_iff_hasQuotientTypeLE isReducedFpAlgebra_of_charP]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := wittDemazureResolutionToSchubert_app_surjective isReducedFpAlgebra_of_charP
      ⟨_, h⟩
    exact ⟨x, (wittDemazureResolutionToLattice_app_apply x).trans
      ((coe_wittDemazureResolutionToSchubert_app_apply x).symm.trans (congrArg Subtype.val hx))⟩
  · rintro ⟨x, hx⟩
    rw [← hx, wittDemazureResolutionToLattice_app_apply]
    exact lattice_mem_schubertWittLatticeSubfunctor x

/-- **The filtration over the exact type is the `p`-adic one.** A point of the Demazure resolution
lies over the locus `Gr_μ` of exact type exactly when its chain is `L i = p ^ i W(A)ⁿ + Λ`. -/
theorem lattice_mem_schubertCellWittLatticeSubfunctor_iff_forall_step_eq
    {x : (wittDemazureResolution p n μ).obj A} :
    x.lattice ∈ (schubertCellWittLatticeSubfunctor p n μ).obj A ↔
      ∀ i, x.step i = Ideal.span {(p : 𝕎 A.obj)} ^ i •
        (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)).toSubmodule ⊔
          x.lattice.toSubmodule := by
  simp only [x.step_eq_pow_smul_sup_iff]
  exact ⟨fun h ↦ N_eq_pow_smul_top_of_mem_schubertCellWittLatticeSubfunctor h x.filtration,
    mem_schubertCellWittLatticeSubfunctor_of_demazureFiltration x.lattice_le x.filtration⟩

/-- **Injectivity over the exact type.** Over every reduced ring `A` with `p = 0`, perfect or not,
two points of the Demazure resolution with the same underlying lattice agree if this lattice lies in
the locus `Gr_μ` of exact type. -/
theorem eq_of_lattice_eq_of_mem_schubertCellWittLatticeSubfunctor
    {x y : (wittDemazureResolution p n μ).obj A} (h : x.lattice = y.lattice)
    (hx : x.lattice ∈ (schubertCellWittLatticeSubfunctor p n μ).obj A) : x = y :=
  (DemazureSublattice.existsUnique_lattice_eq x.lattice_le x.filtration
    (N_eq_pow_smul_top_of_mem_schubertCellWittLatticeSubfunctor hx x.filtration)).unique rfl h.symm

/-- **Unique lifts over the exact type.** Over a perfect ring `A`, every lattice in the locus `Gr_μ`
of exact type underlies exactly one point of the Demazure resolution. -/
theorem existsUnique_lattice_eq_of_mem_schubertCellWittLatticeSubfunctor [PerfectRing A.obj p]
    {Λ : (wittLatticeFunctor p n).obj A}
    (hΛ : Λ ∈ (schubertCellWittLatticeSubfunctor p n μ).obj A) :
    ∃! x : (wittDemazureResolution p n μ).obj A, x.lattice = Λ := by
  obtain ⟨hle, F, -⟩ :=
    mem_schubertCellWittLatticeSubfunctor_iff_exists_demazureFiltration.mp hΛ
  exact ⟨⟨Λ, hle, F⟩, rfl, fun y hy ↦
    eq_of_lattice_eq_of_mem_schubertCellWittLatticeSubfunctor hy (hy ▸ hΛ)⟩

variable (μ) in
/-- **The Demazure resolution is an isomorphism over the exact type.** On perfect rings, the natural
map from the preimage of `Gr_μ` in the Demazure resolution to `Gr_μ` is an isomorphism. The
restriction to perfect rings is expressed by precomposing with an arbitrary functor `F` whose values
are perfect rings, such as the inclusion of the perfect rings with `p = 0` that defines
`TauCeti.AffineGrassmannian.perfectWittLatticeFunctor`. -/
theorem isIso_whiskerLeft_fromPreimage_schubertCellWittLatticeSubfunctor {C : Type*} [Category* C]
    (F : C ⥤ (isReducedFpAlgebra.{u} p).FullSubcategory) (hF : ∀ X, PerfectRing (F.obj X).obj p) :
    IsIso (Functor.whiskerLeft F ((schubertCellWittLatticeSubfunctor p n μ).fromPreimage
      (wittDemazureResolutionToLattice p n μ))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have := hF X
  -- The map sends a point to its lattice.
  have key (x) : (((schubertCellWittLatticeSubfunctor p n μ).fromPreimage
      (wittDemazureResolutionToLattice p n μ)).app (F.obj X) x).val = x.val.lattice :=
    (Subfunctor.coe_fromPreimage_app_apply _ _ x).trans
      (wittDemazureResolutionToLattice_app_apply x.val)
  rw [Functor.whiskerLeft_app, isIso_iff_bijective]
  refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun ⟨Λ, hΛ⟩ ↦ ?_⟩
  · exact eq_of_lattice_eq_of_mem_schubertCellWittLatticeSubfunctor
      ((key x).symm.trans ((congrArg Subtype.val hxy).trans (key y))) x.property
  · obtain ⟨x, rfl, -⟩ := existsUnique_lattice_eq_of_mem_schubertCellWittLatticeSubfunctor hΛ
    exact ⟨⟨x, hΛ⟩, Subtype.ext (key ⟨x, hΛ⟩)⟩

variable (p n) (μ) (k : Type v) [CommRing k]

/-- **The Demazure resolution on perfect `k`-algebras.** A perfect `k`-algebra `S` in which `p = 0`
goes to the points of `TauCeti.AffineGrassmannian.wittDemazureResolution` over `S`, and a map of
`k`-algebras to base change. The value at `S` unfolds to the type of Demazure sublattices of
`W(S)ⁿ`; give its elements this type explicitly to use the structure on them. -/
noncomputable abbrev perfectAlgebraWittDemazureResolution :
    CommAlgCat.PerfectFpAlgCat.{u} p k ⥤ Type u :=
  CommAlgCat.perfectForgetToRing p k ⋙
    ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra ⋙ wittDemazureResolution p n μ

variable {p n μ k}

/-- A map of perfect `k`-algebras acts on the points of the Demazure resolution by base change along
the induced map of Witt vectors. -/
theorem perfectAlgebraWittDemazureResolution_map_apply {S T : CommAlgCat.PerfectFpAlgCat.{u} p k}
    (f : S ⟶ T) (x : DemazureSublattice (Ideal.span {(p : 𝕎 S.obj)}) μ
      (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n))) :
    (perfectAlgebraWittDemazureResolution p n μ k).map f x =
      DemazureSublattice.awayNatCastBaseChange (WittVector.map (f.hom.hom : S.obj →+* T.obj))
        (awayNatCastBaseChange_standard _) x :=
  (rfl)

variable (p n μ k) in
/-- The map from the Demazure resolution to the functor of Witt vector lattices, on perfect
`k`-algebras. It forgets the filtration. -/
noncomputable def perfectAlgebraWittDemazureResolutionToLattice :
    perfectAlgebraWittDemazureResolution.{v, u} p n μ k ⟶ perfectAlgebraWittLatticeFunctor p n k :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ (wittDemazureResolutionToLattice p n μ))

/-- On perfect `k`-algebras, the map to the functor of lattices sends a point of the Demazure
resolution to its lattice. -/
@[simp]
theorem perfectAlgebraWittDemazureResolutionToLattice_app_apply
    {S : CommAlgCat.PerfectFpAlgCat.{u} p k} (x : DemazureSublattice (Ideal.span {(p : 𝕎 S.obj)}) μ
      (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n))) :
    dsimp% (perfectAlgebraWittDemazureResolutionToLattice p n μ k).app S x = x.lattice :=
  (rfl)

variable (p n μ k) in
/-- **The Demazure resolution `D_μ → Gr_{≤μ}` on perfect `k`-algebras.** It sends a lattice with a
Demazure filtration to the lattice. -/
noncomputable def perfectAlgebraWittDemazureResolutionToSchubert :
    perfectAlgebraWittDemazureResolution.{v, u} p n μ k ⟶
      perfectAlgebraSchubertWittLattice p n μ k :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ (wittDemazureResolutionToSchubert p n μ))

variable (p n μ k) in
/-- On perfect `k`-algebras, the map `D_μ → Gr_{≤μ}` followed by the inclusion of `Gr_{≤μ}` is the
map from `D_μ` to the functor of Witt vector lattices. This is not a simp lemma, because
`CategoryTheory.Functor.whiskerLeft_twice` rewrites the inclusion. -/
@[reassoc]
theorem perfectAlgebraWittDemazureResolutionToSchubert_ι :
    perfectAlgebraWittDemazureResolutionToSchubert.{v, u} p n μ k ≫
        Functor.whiskerLeft _ (Functor.whiskerLeft _ (schubertWittLatticeSubfunctor p n μ).ι) =
      perfectAlgebraWittDemazureResolutionToLattice p n μ k := by
  rw [perfectAlgebraWittDemazureResolutionToSchubert, ← Functor.whiskerLeft_comp,
    ← Functor.whiskerLeft_comp, wittDemazureResolutionToSchubert_ι,
    perfectAlgebraWittDemazureResolutionToLattice]

/-- On perfect `k`-algebras, the map to `Gr_{≤μ}` sends a point of the Demazure resolution to its
lattice. -/
@[simp]
theorem coe_perfectAlgebraWittDemazureResolutionToSchubert_app_apply
    {S : CommAlgCat.PerfectFpAlgCat.{u} p k} (x : DemazureSublattice (Ideal.span {(p : 𝕎 S.obj)}) μ
      (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n))) :
    dsimp% ((perfectAlgebraWittDemazureResolutionToSchubert p n μ k).app S x).val = x.lattice :=
  (rfl)

/-- On perfect `k`-algebras, `D_μ → Gr_{≤μ}` is surjective on points over perfect fields. -/
theorem _root_.IsField.perfectAlgebraWittDemazureResolutionToSchubert_app_surjective
    {K : CommAlgCat.PerfectFpAlgCat.{u} p k} (hK : IsField K.obj) :
    Function.Surjective ((perfectAlgebraWittDemazureResolutionToSchubert p n μ k).app K) := by
  obtain ⟨F, _, _, _, _, hF, rfl⟩ := CommAlgCat.PerfectFpAlgCat.exists_eq_mk_of_isField hK
  rw [perfectAlgebraWittDemazureResolutionToSchubert, Functor.whiskerLeft_app,
    Functor.whiskerLeft_app]
  exact wittDemazureResolutionToSchubert_app_surjective (k := F) isReducedFpAlgebra_of_charP

/-- If a map `χ : S ⟶ T` of perfect `k`-algebras with underlying ring map `ρ` sends the point `x` of
the Demazure resolution to `y`, then the lattice of `y` is the base change of the lattice of `x`
along `W(ρ)`. -/
theorem awayNatCastBaseChange_lattice_eq_of_map_eq {S T : CommAlgCat.PerfectFpAlgCat.{u} p k}
    {χ : S ⟶ T} {ρ : S.obj →+* T.obj} (hρ : (χ.hom.hom : S.obj →+* T.obj) = ρ)
    {x : DemazureSublattice (Ideal.span {(p : 𝕎 S.obj)}) μ
      (standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n))}
    {y : DemazureSublattice (Ideal.span {(p : 𝕎 T.obj)}) μ
      (standard (𝕎 T.obj) (Localization.Away (p : 𝕎 T.obj)) (Fin n))}
    (h : (perfectAlgebraWittDemazureResolution p n μ k).map χ x = y) :
    x.lattice.awayNatCastBaseChange (WittVector.map ρ) = y.lattice := by
  subst hρ
  rw [← h, perfectAlgebraWittDemazureResolution_map_apply, x.lattice_awayNatCastBaseChange]

end TauCeti.AffineGrassmannian

namespace CategoryTheory.IsPullback

open TauCeti TauCeti.AffineGrassmannian TauCeti.ProjectiveLattice

universe v u

/-- **The Demazure resolution is an isomorphism over the exact type, after any base change.** Let
`Y` be a functor on perfect `k`-algebras with a map to `Gr_{≤μ}` whose values lie in the locus
`Gr_μ` of exact type. Then the base change `D_μ ×_{Gr_{≤μ}} Y ⟶ Y` is an isomorphism. -/
theorem isIso_snd_perfectAlgebraWittDemazureResolution_of_mem_schubertCellWittLatticeSubfunctor
    {p n : ℕ} [Fact p.Prime] {μ : Fin n → ℕ} {k : Type v} [CommRing k]
    {Z Y : CommAlgCat.PerfectFpAlgCat.{u} p k ⥤ Type u} {f : Z ⟶ Y}
    {x : Z ⟶ perfectAlgebraWittDemazureResolution p n μ k}
    {y : Y ⟶ perfectAlgebraSchubertWittLattice p n μ k}
    (h : IsPullback x f (perfectAlgebraWittDemazureResolutionToSchubert p n μ k) y)
    (hy : ∀ {S : CommAlgCat.PerfectFpAlgCat.{u} p k} (a : Y.obj S),
      (y.app S a).val ∈ (schubertCellWittLatticeSubfunctor p n μ).obj _) :
    IsIso f := by
  let F := CommAlgCat.perfectForgetToRing.{v, u} p k ⋙
    ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra
  let W := (Functor.whiskeringLeft _ _ (Type u)).obj F
  let G := schubertCellWittLatticeSubfunctor p n μ
  let i := W.map (schubertWittLatticeSubfunctor p n μ).ι
  -- The square remains cartesian over the functor of lattices, where `y` factors through `Gr_μ`.
  -- For naturality: by definition `y ≫ i` sends `a` to the lattice `(y.app S a).val`, and
  -- `W.obj G.toFunctor` acts on underlying lattices as the functor of lattices does.
  let y' : Y ⟶ W.obj G.toFunctor :=
    { app S := TypeCat.ofHom fun a ↦ ⟨(y.app S a).val, hy a⟩
      naturality S T φ := ConcreteCategory.hom_ext _ _ fun a ↦ Subtype.ext
        (NatTrans.naturality_apply (y ≫ i) φ a) }
  -- Both sides send a point `a` to the lattice of `y a`, by definition of `y'`.
  have hy' : y ≫ i = y' ≫ W.map G.ι := rfl
  -- Whiskering twice is whiskering along the composite `F`, by definition.
  have hW : perfectAlgebraWittDemazureResolutionToSchubert p n μ k =
      W.map (wittDemazureResolutionToSchubert p n μ) := rfl
  have h' : IsPullback x f (W.map (wittDemazureResolutionToLattice p n μ)) (y' ≫ W.map G.ι) := by
    rw [← hy', ← wittDemazureResolutionToSchubert_ι, W.map_comp, ← hW]
    exact h.comp_mono i
  have : IsIso (W.map (G.fromPreimage (wittDemazureResolutionToLattice p n μ))) :=
    isIso_whiskerLeft_fromPreimage_schubertCellWittLatticeSubfunctor μ F
      fun S ↦ inferInstanceAs (PerfectRing S.obj p)
  exact (h'.of_right' ((G.isPullback_fromPreimage (wittDemazureResolutionToLattice p n μ)).map
    W)).isIso_snd_of_isIso

end CategoryTheory.IsPullback
