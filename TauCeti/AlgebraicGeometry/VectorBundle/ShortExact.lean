/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.FiniteLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.ShortExact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.CategoryTheory.Abelian.CommSq.ShortExact
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Extensions and kernels of finite locally free sheaves

Let `0 → E → M → G → 0` be a short exact sequence of `𝒪_X`-modules on a scheme `X` whose end terms
`E` and `G` are finite locally free. Then `M` is finite locally free, and its rank is the sum of the
ranks of `E` and `G` at every point. If instead `M` and `G` are finite locally free, then so is the
kernel `E`. Pullback along any morphism, and tensoring with any `𝒪_X`-module, keep such a sequence
short exact, because the stalks of `G` are free, hence flat.

Over an affine open `U`, taking sections gives a short exact sequence
`0 → Γ(E, U) → Γ(M, U) → Γ(G, U) → 0` of modules over `Γ(X, U)`
(`AlgebraicGeometry.Scheme.Modules.shortExact_map_sectionsFunctor`), which splits since `Γ(G, U)`
is projective (`AlgebraicGeometry.Scheme.Modules.nonempty_linearEquiv_prod_sections`). So `Γ(E, U)`
is a direct summand of `Γ(M, U)`, and is finitely generated and projective if `M` is finite locally
free. If instead `E` and `G` are finite locally free, then `Γ(M, U) ≅ Γ(E, U) × Γ(G, U)` is finitely
generated and projective, and the rank of `M` at a point of `U`, being the rank of `Γ(M, U)` at the
corresponding prime (`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rankAtStalk_sections`), is
the sum of the ranks.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.isClosedUnderExtensions_isFiniteLocallyFree`: finite locally
  free `𝒪_X`-modules are closed under extensions;
* `CategoryTheory.ShortComplex.ShortExact.isFiniteLocallyFree_X₁`: the kernel of a surjection of
  finite locally free `𝒪_X`-modules is finite locally free;
* `AlgebraicGeometry.Scheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree_X₃`: pullback
  along any morphism preserves a short exact sequence whose last term is finite locally free;
* `AlgebraicGeometry.Scheme.Modules.shortExact_map_tensorLeft_of_isFiniteLocallyFree_X₃`: so does
  tensoring with an arbitrary `𝒪_X`-module;
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_bicartesianSq` and
  `AlgebraicGeometry.Scheme.Modules.bicartesianSq_map_pullback_of_isFiniteLocallyFree`: the first
  corner of a bicartesian square of modules is finite locally free if the other three are, and
  pullback preserves the square if the last corner is finite locally free;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_of_shortExact`: the rank is additive
  on short exact sequences;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.ofShortExact`: the middle term of an
  extension of fixed-rank sheaves, bundled with the sum of their ranks;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_add_rank_apply_of_bicartesianSq_hom`
  and `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.bicartesianSq_pullback_map_hom`: ranks and
  pullback of the squares of finite locally free sheaves that are bicartesian as squares of modules.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Exercise 5.16(d)

The statement on pullback generalizes `Grassmannians.FlagProjective.shortExact_map_pullback` in
Richard Eager's unpublished Lean formalization of Grassmannians, which takes all three terms finite
locally free and compares ranks over affine opens. The proof here uses flatness of the stalks of
the last term instead.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- **Extensions of finite locally free sheaves.** Finite locally free `𝒪_X`-modules are closed
under extensions: in a short exact sequence `0 → E → M → G → 0` of `𝒪_X`-modules with `E` and `G`
finite locally free, `M` is finite locally free. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isClosedUnderExtensions_isFiniteLocallyFree
    (X : Scheme.{u}) :
    ObjectProperty.IsClosedUnderExtensions (Scheme.Modules.isFiniteLocallyFree X) where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have := S.X₁.isQuasicoherent_of_isFiniteLocallyFree h₁
    have := S.X₃.isQuasicoherent_of_isFiniteLocallyFree h₃
    have : S.X₂.IsQuasicoherent :=
      (Scheme.Modules.isQuasicoherent X).prop_X₂_of_shortExact hS ‹_› ‹_›
    refine S.X₂.isFiniteLocallyFree_iff_forall_isAffineOpen.2 fun U hU ↦ ?_
    obtain ⟨_, _⟩ := S.X₁.isFiniteLocallyFree_iff_forall_isAffineOpen.1 h₁ U hU
    obtain ⟨_, _⟩ := S.X₃.isFiniteLocallyFree_iff_forall_isAffineOpen.1 h₃ U hU
    obtain ⟨e⟩ := Scheme.Modules.nonempty_linearEquiv_prod_sections hS hU
    exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

/-- **Kernels of surjections of vector bundles.** In a short exact sequence `0 → K → M → G → 0` of
`𝒪_X`-modules with `M` and `G` finite locally free, `K` is finite locally free. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.isFiniteLocallyFree_X₁
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₂ : Scheme.Modules.isFiniteLocallyFree X S.X₂)
    (h₃ : Scheme.Modules.isFiniteLocallyFree X S.X₃) :
    Scheme.Modules.isFiniteLocallyFree X S.X₁ := by
  have := S.X₂.isQuasicoherent_of_isFiniteLocallyFree h₂
  have := S.X₃.isQuasicoherent_of_isFiniteLocallyFree h₃
  have : S.X₁.IsQuasicoherent :=
    (Scheme.Modules.isQuasicoherent X).prop_of_isLimit_kernelFork hS.fIsKernel ‹_› ‹_›
  refine S.X₁.isFiniteLocallyFree_iff_forall_isAffineOpen.2 fun U hU ↦ ?_
  obtain ⟨_, _⟩ := S.X₂.isFiniteLocallyFree_iff_forall_isAffineOpen.1 h₂ U hU
  obtain ⟨_, _⟩ := S.X₃.isFiniteLocallyFree_iff_forall_isAffineOpen.1 h₃ U hU
  obtain ⟨e⟩ := Scheme.Modules.nonempty_linearEquiv_prod_sections hS hU
  have : Module.Finite Γ(X, U) (Γ(S.X₁, U) × Γ(S.X₃, U)) := Module.Finite.equiv e
  have : Module.Projective Γ(X, U) (Γ(S.X₁, U) × Γ(S.X₃, U)) := Module.Projective.of_equiv e
  exact ⟨Module.Finite.of_surjective (LinearMap.fst Γ(X, U) Γ(S.X₁, U) Γ(S.X₃, U))
    LinearMap.fst_surjective, Module.Projective.of_split (LinearMap.inl Γ(X, U) _ Γ(S.X₃, U))
      (LinearMap.fst Γ(X, U) _ _) (LinearMap.fst_comp_inl _ _ _)⟩

/-- **Pullback of a short exact sequence with finite locally free last term.** Pullback along any
morphism `f : Y ⟶ X` carries a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of `𝒪_X`-modules with
`M₃` finite locally free to a short exact sequence `0 → f^* M₁ → f^* M₂ → f^* M₃ → 0`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree_X₃
    {Y : Scheme.{u}} (f : Y ⟶ X) {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₃ : Scheme.Modules.isFiniteLocallyFree X S.X₃) :
    (S.map (Scheme.Modules.pullback f)).ShortExact :=
  SheafOfModules.shortExact_map_pullback_of_isFiniteLocallyFree_X₃ (𝒪X := X.sheaf) (𝒪Y := Y.sheaf)
    f.toRingCatSheafHom hS h₃

open MonoidalCategory in
/-- **Tensoring a short exact sequence with finite locally free last term.** Tensoring with any
`𝒪_X`-module `G`, flat or not, carries a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of
`𝒪_X`-modules with `M₃` finite locally free to a short exact sequence
`0 → G ⊗ M₁ → G ⊗ M₂ → G ⊗ M₃ → 0`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.shortExact_map_tensorLeft_of_isFiniteLocallyFree_X₃
    (G : X.Modules) {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₃ : Scheme.Modules.isFiniteLocallyFree X S.X₃) : (S.map (tensorLeft G)).ShortExact :=
  SheafOfModules.shortExact_map_tensorLeft_of_flat_X₃ (R := X.sheaf) hS (fun x ↦
    have := _root_.SheafOfModules.free_stalk_of_isFiniteLocallyFree (R := X.sheaf) h₃ x
    inferInstance) G

/-- In a bicartesian square of `𝒪_X`-modules whose last three corners are finite locally free, the
first corner is finite locally free. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_bicartesianSq
    {M₁ M₂ M₃ M₄ : X.Modules} {t : M₁ ⟶ M₂} {l : M₁ ⟶ M₃} {r : M₂ ⟶ M₄} {b : M₃ ⟶ M₄}
    (sq : BicartesianSq t l r b) (h₂ : Scheme.Modules.isFiniteLocallyFree X M₂)
    (h₃ : Scheme.Modules.isFiniteLocallyFree X M₃) (h₄ : Scheme.Modules.isFiniteLocallyFree X M₄) :
    Scheme.Modules.isFiniteLocallyFree X M₁ :=
  sq.shortExact_shortComplex.isFiniteLocallyFree_X₁
    ((Scheme.Modules.isFiniteLocallyFree X).prop_biprod h₂ h₃) h₄

/-- **Pullback of a bicartesian square with finite locally free last corner.** Pullback along any
morphism of schemes preserves the bicartesian squares of modules whose last corner is finite locally
free. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.bicartesianSq_map_pullback_of_isFiniteLocallyFree
    {Y : Scheme.{u}} (f : Y ⟶ X) {M₁ M₂ M₃ M₄ : X.Modules} {t : M₁ ⟶ M₂} {l : M₁ ⟶ M₃}
    {r : M₂ ⟶ M₄} {b : M₃ ⟶ M₄} (sq : BicartesianSq t l r b)
    (h₄ : Scheme.Modules.isFiniteLocallyFree X M₄) :
    BicartesianSq ((Scheme.Modules.pullback f).map t) ((Scheme.Modules.pullback f).map l)
      ((Scheme.Modules.pullback f).map r) ((Scheme.Modules.pullback f).map b) :=
  .of_shortExact_shortComplex ((Scheme.Modules.pullback f).map_commSq sq.toCommSq) <|
    ShortComplex.shortExact_of_iso
      (sq.toCommSq.shortComplexMapIso (F := Scheme.Modules.pullback f))
      (Scheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree_X₃ f
        sq.shortExact_shortComplex h₄)

namespace FiniteLocallyFreeSheaf

/-- **Additivity of the rank.** In a short exact sequence `0 → E → F → G → 0` of finite locally free
sheaves, the rank of `F` at every point is the sum of the ranks of `E` and `G`. -/
theorem rank_apply_of_shortExact {E F G : FiniteLocallyFreeSheaf X} {f : E.obj ⟶ F.obj}
    {g : F.obj ⟶ G.obj} {hz : f ≫ g = 0} (h : (ShortComplex.mk f g hz).ShortExact) (x : X) :
    F.rank x = E.rank x + G.rank x := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  obtain ⟨_, _⟩ := E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.1 E.property U hU
  obtain ⟨_, _⟩ := G.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.1 G.property U hU
  obtain ⟨e⟩ := Scheme.Modules.nonempty_linearEquiv_prod_sections h hU
  have hx : hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  rw [← hx, ← F.rankAtStalk_sections hU, ← E.rankAtStalk_sections hU,
    ← G.rankAtStalk_sections hU, Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_prod,
    Pi.add_apply]

namespace FixedRank

variable {n r : ℕ} {E : FixedRank X n} {G : FixedRank X r} {M : X.Modules}
  {f : E.obj.obj ⟶ M} {g : M ⟶ G.obj.obj} {hz : f ≫ g = 0}

-- Expose the underlying module so the original sequence maps can be used with the bundled term.
/-- In a short exact sequence `0 → E → M → G → 0` with `E` and `G` finite locally free of constant
ranks `n` and `r`, the middle term `M` as a finite locally free sheaf of rank `n + r`. -/
@[expose]
def ofShortExact (h : (ShortComplex.mk f g hz).ShortExact) : FixedRank X (n + r) :=
  let F : FiniteLocallyFreeSheaf X :=
    ⟨M, (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact h
      E.obj.property G.obj.property⟩
  ⟨F, (isConstantRank_iff F (n + r)).2 fun x ↦ (rank_apply_of_shortExact (F := F) h x).trans
    (congrArg₂ Nat.add (E.rank_apply x) (G.rank_apply x))⟩

/-- The underlying `𝒪_X`-module of `ofShortExact` is the middle term of the sequence. -/
@[simp]
lemma ofShortExact_obj_obj (h : (ShortComplex.mk f g hz).ShortExact) :
    (ofShortExact h).obj.obj = M :=
  (rfl)

end FixedRank

section BicartesianSq

/-! A commutative square of finite locally free sheaves whose underlying square of `𝒪_X`-modules is
bicartesian is an exact sequence `0 → E₁ → E₂ ⊞ E₃ → E₄ → 0`. -/

variable {E₁ E₂ E₃ E₄ : FiniteLocallyFreeSheaf X} {t : E₁ ⟶ E₂} {l : E₁ ⟶ E₃} {r : E₂ ⟶ E₄}
  {b : E₃ ⟶ E₄}

/-- A square of finite locally free sheaves is bicartesian if the underlying square of
`𝒪_X`-modules is. -/
theorem bicartesianSq_of_bicartesianSq_hom (sq : BicartesianSq t.hom l.hom r.hom b.hom) :
    BicartesianSq t l r b :=
  .of_isPullback_isPushout
    (.of_map_of_faithful (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)) sq.toIsPullback)
    (.of_map_of_faithful (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)) sq.toIsPushout)

/-- The short complex of a bicartesian square of finite locally free sheaves is short exact as a
sequence of `𝒪_X`-modules. -/
theorem shortExact_map_shortComplex_of_bicartesianSq_hom
    (sq : BicartesianSq t.hom l.hom r.hom b.hom) :
    ((bicartesianSq_of_bicartesianSq_hom sq).toIsPushout.shortComplex.map
      (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X))).ShortExact :=
  ShortComplex.shortExact_of_iso
    ((bicartesianSq_of_bicartesianSq_hom sq).toIsPushout.toCommSq.shortComplexMapIso
      (F := ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X))).symm
    sq.shortExact_shortComplex

/-- In a bicartesian square of finite locally free sheaves, the ranks of the two pairs of opposite
corners have the same sum. -/
theorem rank_apply_add_rank_apply_of_bicartesianSq_hom
    (sq : BicartesianSq t.hom l.hom r.hom b.hom) (x : X) :
    E₁.rank x + E₄.rank x = E₂.rank x + E₃.rank x := by
  rw [← rank_biprod_apply E₂ E₃]
  exact (rank_apply_of_shortExact (F := E₂ ⊞ E₃)
    (shortExact_map_shortComplex_of_bicartesianSq_hom sq) x).symm

/-- Pullback along any morphism of schemes preserves the squares of finite locally free sheaves
that are bicartesian as squares of modules. -/
theorem bicartesianSq_pullback_map_hom {Y : Scheme.{u}} (f : Y ⟶ X)
    (sq : BicartesianSq t.hom l.hom r.hom b.hom) :
    BicartesianSq ((pullback f).map t).hom ((pullback f).map l).hom ((pullback f).map r).hom
      ((pullback f).map b).hom := by
  have h := Scheme.Modules.bicartesianSq_map_pullback_of_isFiniteLocallyFree f sq E₄.property
  let e (E : FiniteLocallyFreeSheaf X) := (pullbackCompιIso f).symm.app E
  have w {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) := (pullbackCompιIso f).inv.naturality φ
  exact .of_isPullback_isPushout
    (h.toIsPullback.of_iso (e E₁) (e E₂) (e E₃) (e E₄) (w t) (w l) (w r) (w b))
    (h.toIsPushout.of_iso (e E₁) (e E₂) (e E₃) (e E₄) (w t) (w l) (w r) (w b))

end BicartesianSq

end FiniteLocallyFreeSheaf

end TauCeti.AlgebraicGeometry
