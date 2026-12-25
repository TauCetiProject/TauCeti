/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Sets.Closeds
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.Topology.LocallyConstant.Fiber

/-!
# The rank of a finite locally free sheaf

A finite locally free sheaf `E` on a scheme `X` is free on a finite basis over an open
neighbourhood of every point. Its rank at `x` is the number of elements of such a basis around
`x`. This does not depend on the neighbourhood or on the basis: two bases around `x` restrict to
bases of `E` over their common neighbourhood `W`, and since `Γ(X, W)` is a nonzero commutative
ring, isomorphic finite free sheaves over `W` have bases of the same cardinality. As the same
basis computes the rank at every point of its neighbourhood, the rank is a locally constant
function `X → ℕ`. It need not be constant: on a disconnected scheme the rank may differ between
components.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank`: the rank of a finite locally free
  sheaf, as a locally constant function on `X`, computed on any local basis by
  `FiniteLocallyFreeSheaf.rank_apply_eq_natCard`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rankLocus`: the clopen locus where the rank
  takes a given value;
* `FiniteLocallyFreeSheaf.exists_bijective_linearCombination`: near every point `x` there is a
  local frame of `rank E x` sections, a basis of the sections over every smaller open;
* `FiniteLocallyFreeSheaf.rank_eq_of_iso`, `FiniteLocallyFreeSheaf.rank_free_apply`,
  `FiniteLocallyFreeSheaf.rank_pullback_apply` and `FiniteLocallyFreeSheaf.rank_pullback`: the
  rank is invariant under isomorphism, is `|I|` for the free sheaf on `I`, and is preserved by
  pullback;
* `AlgebraicGeometry.Scheme.Modules.rank_pullback_preimage_apply` and
  `AlgebraicGeometry.Scheme.Modules.rank_pullback_preimage`: the rank of `g^* F` over `g⁻¹(U)`, for
  a sheaf `F` that is finite locally free over an open `U`;
* `FiniteLocallyFreeSheaf.forall_rank_eq_iff_forall_pullback_of_jointlySurjective`: a prescribed
  rank can be checked on a jointly surjective family;
* `FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero`: the finite locally free sheaves
  of rank zero at every point are exactly the zero sheaves;
* `FiniteLocallyFreeSheaf.rank_biprod_apply` and `FiniteLocallyFreeSheaf.rank_tensor_apply`: rank
  is additive under direct sums and multiplicative under tensor products;
* `FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one`: the invertible sheaves are exactly
  the finite locally free sheaves of rank one at every point, so that the fully faithful inclusion
  `InvertibleSheaf.toFiniteLocallyFree` identifies `InvertibleSheaf X` with the rank-one objects
  (`InvertibleSheaf.rank_toFiniteLocallyFree_apply`).

## References

* [The Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Section 5
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- Two bases of an `𝒪_X`-module over open neighbourhoods of a common point have the same number of
elements, as soon as the first is finite (the second is then finite too). -/
theorem natCard_generatingSections_eq_of_mem
    {M : X.Modules} {U V : X.Opens} {x : X} (hU : x ∈ U) (hV : x ∈ V)
    (σ : (M.over U).GeneratingSections) (τ : (M.over V).GeneratingSections)
    [IsIso σ.π] [IsIso τ.π] [Finite σ.I] : Nat.card σ.I = Nat.card τ.I := by
  let W : X.Opens := U ⊓ V
  have : Nonempty W := ⟨⟨x, hU, hV⟩⟩
  let f : W ⟶ U := homOfLE inf_le_left
  let g : W ⟶ V := homOfLE inf_le_right
  have : σ.IsFiniteType := ⟨inferInstance⟩
  have : Finite (σ.restrict f).I :=
    (SheafOfModules.GeneratingSections.isFiniteType_restrict σ f).finite
  have := SheafOfModules.GeneratingSections.isIso_restrict_π σ f
  have := SheafOfModules.GeneratingSections.isIso_restrict_π τ g
  -- The ring of sections of the restricted structure sheaf over the terminal object of the slice
  -- is `Γ(X, W)`, which is nonzero because `W` is nonempty.
  have : Nontrivial ((SheafOfModules.ringCatSheaf (X.sheaf.over W)).obj.obj
      (Opposite.op (Over.mk (𝟙 W)))) := inferInstanceAs (Nontrivial Γ(X, W))
  rw [← congrArg Nat.card (SheafOfModules.GeneratingSections.restrict_I σ f),
    ← congrArg Nat.card (SheafOfModules.GeneratingSections.restrict_I τ g)]
  -- The isomorphism is elaborated on its own: against the expected type, phrased with the
  -- structure sheaf of the slice, instance search does not find the `IsIso` instances above.
  exact SheafOfModules.natCard_eq_of_iso_free (R := X.sheaf.over W)
    (asIso (σ.restrict f).π ≪≫ (asIso (τ.restrict g).π).symm :) (Opposite.op (Over.mk (𝟙 W)))

namespace FiniteLocallyFreeSheaf

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

/-- A finite locally free sheaf is free on a finite basis over some open neighbourhood of each
point. -/
theorem exists_generatingSections (E : FiniteLocallyFreeSheaf X) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (σ : (E.obj.over U).GeneratingSections),
      IsIso σ.π ∧ Finite σ.I := by
  obtain ⟨q, hq, hq'⟩ :=
    (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType E.obj).1
      E.property
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff _ _).1 q.coversTop).exists_mem x
  exact ⟨q.X i, hi, q.generators i, hq.isIso i, (hq'.isFiniteType i).finite⟩

/-- The number of elements of a finite basis of `E` over a neighbourhood of `x`, for the basis
chosen by `exists_generatingSections`. -/
private def rankAt (E : FiniteLocallyFreeSheaf X) (x : X) : ℕ :=
  Nat.card (E.exists_generatingSections x).choose_spec.choose_spec.choose.I

private theorem rankAt_eq (E : FiniteLocallyFreeSheaf X) {U : X.Opens} {x : X} (hx : x ∈ U)
    (σ : (E.obj.over U).GeneratingSections) [IsIso σ.π] :
    E.rankAt x = Nat.card σ.I := by
  obtain ⟨_, _⟩ := (E.exists_generatingSections x).choose_spec.choose_spec.choose_spec
  exact natCard_generatingSections_eq_of_mem
    (E.exists_generatingSections x).choose_spec.choose hx _ σ

/-- The rank of a finite locally free sheaf `E` on `X`, as a locally constant function on `X`.
Its value at `x` is the number of elements of a basis of `E` over any open neighbourhood of `x`
on which `E` is free (`rank_apply_eq_natCard`). -/
def rank (E : FiniteLocallyFreeSheaf X) : LocallyConstant X ℕ where
  toFun := E.rankAt
  isLocallyConstant := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun x ↦ ?_
    obtain ⟨U, hx, σ, _, _⟩ := E.exists_generatingSections x
    exact ⟨U, U.isOpen, hx, fun y hy ↦ by rw [E.rankAt_eq hy σ, E.rankAt_eq hx σ]⟩

/-- The rank of `E` at `x` is the number of elements of any basis of `E` over an open
neighbourhood of `x`. -/
theorem rank_apply_eq_natCard (E : FiniteLocallyFreeSheaf X) {U : X.Opens} {x : X}
    (hx : x ∈ U) (σ : (E.obj.over U).GeneratingSections) [IsIso σ.π] :
    E.rank x = Nat.card σ.I :=
  E.rankAt_eq hx σ

/-- **Local frames.** A finite locally free sheaf `E` has a local frame of `rank E x` sections
near every point `x`: there are an open neighbourhood `V` of `x` and sections `t i` of `E` over `V`,
indexed by a type with `rank E x` elements, whose restrictions to every open `W ⊆ V` form a basis
of the sections of `E` over `W`. -/
theorem exists_bijective_linearCombination (E : FiniteLocallyFreeSheaf X) (x : X) :
    ∃ (ι : Type u) (_ : Fintype ι), Fintype.card ι = E.rank x ∧
      ∃ (V : X.Opens) (_ : x ∈ V) (t : ι → Γ(E.obj, V)), ∀ (W : X.Opens) (i : W ⟶ V),
        Function.Bijective (Fintype.linearCombination Γ(X, W)
          fun k ↦ E.obj.presheaf.map i.op (t k)) := by
  obtain ⟨V, hx, σ, hπ, hfin⟩ := E.exists_generatingSections x
  have := Fintype.ofFinite σ.I
  refine ⟨σ.I, inferInstance, by rw [E.rank_apply_eq_natCard hx σ, Nat.card_eq_fintype_card],
    V, hx, fun k ↦ (σ.s k).eval (Opposite.op (Over.mk (𝟙 V))), fun W i ↦ ?_⟩
  have hb := TauCeti.SheafOfModules.bijective_linearCombination_of_isIso (R := X.sheaf.over V)
    (M := E.obj.over V) σ.s (hs := hπ) (Opposite.op (Over.mk i))
  have hres (j : σ.I) : (σ.s j).eval (Opposite.op (Over.mk i)) =
      E.obj.presheaf.map i.op ((σ.s j).eval (Opposite.op (Over.mk (𝟙 V)))) :=
    (PresheafOfModules.sections_property _ (Over.homMk i : Over.mk i ⟶ Over.mk (𝟙 V)).op).symm
  have hfun : (fun j ↦ E.obj.presheaf.map i.op ((σ.s j).eval (Opposite.op (Over.mk (𝟙 V))))) =
      fun j ↦ (σ.s j).eval (Opposite.op (Over.mk i)) := funext fun j ↦ (hres j).symm
  rw [hfun]
  exact hb

/-- The characteristic equation of `rank`, for a basis of a module equal to the underlying module
and with the instance arguments passed explicitly. It is used where the underlying module is only
propositionally equal to the module the basis is given on, or where instance search does not
recognize the hypotheses on the basis. -/
private theorem rank_apply_eq_natCard_of_obj_eq (E : FiniteLocallyFreeSheaf X) {M : X.Modules}
    (h : E.obj = M) {U : X.Opens} {x : X} (hx : x ∈ U) (σ : (M.over U).GeneratingSections)
    (hσ : IsIso σ.π) : E.rank x = Nat.card σ.I := by
  subst h
  exact E.rank_apply_eq_natCard hx σ

/-- Isomorphic finite locally free sheaves have the same rank. -/
theorem rank_eq_of_iso {E F : FiniteLocallyFreeSheaf X} (e : E.obj ≅ F.obj) :
    E.rank = F.rank := by
  ext x
  obtain ⟨U, hx, σ, hσ, -⟩ := E.exists_generatingSections x
  let p := ((SheafOfModules.overFunctor X.ringCatSheaf U).mapIso e).hom
  rw [E.rank_apply_eq_natCard hx σ, F.rank_apply_eq_natCard_of_obj_eq rfl hx (σ.ofEpi p)
    (SheafOfModules.GeneratingSections.isIso_ofEpi_π σ p hσ),
    SheafOfModules.GeneratingSections.ofEpi_I]

/-- The free sheaf on a finite type `I` has rank `|I|` at every point. -/
@[simp]
theorem rank_free_apply (I : Type u) [Finite I] (x : X) :
    (free X I).rank x = Nat.card I :=
  -- The global basis of the free sheaf, restricted to `⊤`; its index type is `I` itself.
  let σ := (SheafOfModules.free.generatingSections (R := X.ringCatSheaf) I).localGeneratorsData
  (free X I).rank_apply_eq_natCard_of_obj_eq (free_obj X I) (Opens.mem_top x)
    (σ.generators (⊤ : X.Opens))
    (SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.isIso (q := σ) (⊤ : X.Opens))

/-- The rank of the pullback of a finite locally free sheaf `E` along `f : X ⟶ Y` at `x` is the
rank of `E` at `f x`. -/
@[simp]
theorem rank_pullback_apply {Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y)
    (x : X) : ((pullback f).obj E).rank x = E.rank (f x) := by
  obtain ⟨U, hx, σ, hσ, -⟩ := E.exists_generatingSections (f x)
  let τ := σ.mapIso (Scheme.Modules.pullbackOver f U) (Scheme.Modules.pullbackOverUnitIso f U)
    (Scheme.Modules.pullbackOverObjIso f U E.obj)
  have hτ : Nat.card τ.I = Nat.card σ.I :=
    congrArg Nat.card (SheafOfModules.GeneratingSections.mapIso_I _ _ _ _)
  rw [E.rank_apply_eq_natCard hx σ, ← hτ]
  exact ((pullback f).obj E).rank_apply_eq_natCard_of_obj_eq (pullback_obj_obj f E)
    (U := f ⁻¹ᵁ U) hx τ (SheafOfModules.GeneratingSections.isIso_mapIso_π _ _ _ _)

/-- The rank at `x` of the pullback of `E` along `f`, given as the pullback sheaf of modules with a
proof that it is finite locally free, is the rank of `E` at `f x`. -/
@[simp]
theorem rank_mk_pullback_obj_apply {Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y)
    (h : Scheme.Modules.isFiniteLocallyFree X ((Scheme.Modules.pullback f).obj E.obj)) (x : X) :
    rank ⟨_, h⟩ x = E.rank (f x) := by
  rw [rank_eq_of_iso (E := ⟨_, h⟩) (F := (pullback f).obj E) (eqToIso (pullback_obj_obj f E).symm),
    rank_pullback_apply]

/-- If `F` is finite locally free over an open `U`, then the rank of `g^* F` at a point of `g⁻¹(U)`
is the rank of `F` at its image in `U`. The left-hand side does not determine `hF`, so `simp` needs
it as an argument: `simp [hF]`. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.rank_pullback_preimage_apply {X' : Scheme.{u}}
    (g : X' ⟶ X) (F : X.Modules) (U : X.Opens)
    (hF : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback U.ι).obj F))
    (x : (g ⁻¹ᵁ U).toScheme) :
    rank ⟨(Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback g).obj F),
        Scheme.Modules.isFiniteLocallyFree_pullback_preimage g F U hF⟩ x =
      rank ⟨(Scheme.Modules.pullback U.ι).obj F, hF⟩ ((g ∣_ U) x) := by
  rw [← rank_eq_of_iso
      (E := ⟨_, Scheme.Modules.isFiniteLocallyFree_pullback (g ∣_ U) hF⟩)
      (F := ⟨_, Scheme.Modules.isFiniteLocallyFree_pullback_preimage g F U hF⟩)
      ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨morphismRestrict_ι g U⟩).app F),
    rank_mk_pullback_obj_apply (g ∣_ U) ⟨_, hF⟩]

/-- If `F` is finite locally free of constant rank `r` over an open `U`, then so is `g^* F` over
`g⁻¹(U)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.rank_pullback_preimage {X' : Scheme.{u}}
    (g : X' ⟶ X) (F : X.Modules) (r : ℕ) (U : X.Opens)
    (hF : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback U.ι).obj F))
    (hr : ∀ x, rank ⟨(Scheme.Modules.pullback U.ι).obj F, hF⟩ x = r) (x : (g ⁻¹ᵁ U).toScheme) :
    rank ⟨(Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback g).obj F),
      Scheme.Modules.isFiniteLocallyFree_pullback_preimage g F U hF⟩ x = r := by
  simp [hF, hr]

/-- The rank of the pullback of a finite locally free sheaf `E` along `f : X ⟶ Y` is the rank of
`E` composed with `f`. -/
theorem rank_pullback {Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    ((pullback f).obj E).rank = E.rank.comap f.base.hom :=
  LocallyConstant.ext fun x ↦ by simp

/-- To check that a vector bundle has rank `n` everywhere, it suffices to check its
pullbacks along any jointly surjective family. -/
theorem forall_rank_eq_iff_forall_pullback_of_jointlySurjective
    {ι : Type*} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X) (h : ∀ x : X, ∃ i, x ∈ Set.range (f i))
    (E : FiniteLocallyFreeSheaf X) (n : ℕ) :
    (∀ x, E.rank x = n) ↔ ∀ i y, ((pullback (f i)).obj E).rank y = n := by
  simp only [rank_pullback_apply]
  refine ⟨fun he i y ↦ he _, fun he x ↦ ?_⟩
  obtain ⟨i, y, rfl⟩ := h x
  exact he i y

/-- A finite locally free sheaf is zero exactly when it has rank zero at every point: around each
point it is then free on an empty basis, hence zero on the members of an open cover. -/
theorem isZero_obj_iff_forall_rank_eq_zero (E : FiniteLocallyFreeSheaf X) :
    IsZero E.obj ↔ ∀ x, E.rank x = 0 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hP : IsZero (free X PEmpty).obj := TauCeti.SheafOfModules.isZero_free PEmpty
    rw [rank_eq_of_iso (h.iso hP), rank_free_apply, Nat.card_of_isEmpty]
  choose U hx σ hσ hI using E.exists_generatingSections
  refine (Scheme.Modules.isZero_iff_of_iSup_eq_top U
    (eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hx x⟩) E.obj).2 fun x ↦ ?_
  have := hσ x
  have := hI x
  have : IsEmpty (σ x).I := by
    rw [← Finite.card_eq_zero_iff, ← E.rank_apply_eq_natCard (hx x), h]
  -- The restriction of `E` to `U x` is, up to the equivalence of the slice site over `U x` with
  -- the open subscheme, the free sheaf on the empty basis `(σ x).I`.
  exact ((Scheme.Modules.overEquiv (U x)).functor.map_isZero
    ((TauCeti.SheafOfModules.isZero_free _).of_iso (asIso (σ x).π).symm)).of_iso
      ((Scheme.Modules.overFunctorEquiv (U x)).app E.obj).symm

/-- Two finite locally free sheaves are free on finite bases over a common open neighbourhood of
each point: the intersection of neighbourhoods on which each of them is free. -/
private theorem exists_generatingSections_pair (E F : FiniteLocallyFreeSheaf X) (x : X) :
    ∃ (W : X.Opens) (_ : x ∈ W) (σ : (E.obj.over W).GeneratingSections)
      (τ : (F.obj.over W).GeneratingSections), IsIso σ.π ∧ Finite σ.I ∧ IsIso τ.π ∧ Finite τ.I := by
  obtain ⟨U, hxU, σ, hσ, hI⟩ := E.exists_generatingSections x
  obtain ⟨V, hxV, τ, hτ, hJ⟩ := F.exists_generatingSections x
  have : σ.IsFiniteType := ⟨hI⟩
  have : τ.IsFiniteType := ⟨hJ⟩
  exact ⟨U ⊓ V, ⟨hxU, hxV⟩, σ.restrict (homOfLE inf_le_left), τ.restrict (homOfLE inf_le_right),
    SheafOfModules.GeneratingSections.isIso_restrict_π σ _,
    (SheafOfModules.GeneratingSections.isFiniteType_restrict σ _).finite,
    SheafOfModules.GeneratingSections.isIso_restrict_π τ _,
    (SheafOfModules.GeneratingSections.isFiniteType_restrict τ _).finite⟩

/-- The rank of a direct sum is the sum of the ranks of its summands. -/
@[simp]
theorem rank_biprod_apply (E F : FiniteLocallyFreeSheaf X) (x : X) :
    (E ⊞ F).rank x = E.rank x + F.rank x := by
  obtain ⟨W, hx, σ, τ, hσ, hI, hτ, hJ⟩ := exists_generatingSections_pair E F x
  have : σ.IsFiniteType := ⟨hI⟩
  have : τ.IsFiniteType := ⟨hJ⟩
  -- The direct sum of the two bases, transported to the restriction of the direct sum.
  let e : E.obj.over W ⊞ F.obj.over W ≅ (E ⊞ F).obj.over W :=
    (SheafOfModules.overBiprodIso E.obj F.obj W).symm ≪≫
      (SheafOfModules.overFunctor X.ringCatSheaf W).mapIso
        ((ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)).mapBiprod E F).symm
  let ρ := SheafOfModules.GeneratingSections.equivOfIso e (σ.biprod τ)
  have : Finite ρ.I := (SheafOfModules.GeneratingSections.isFiniteType_equivOfIso e _).finite
  rw [(E ⊞ F).rank_apply_eq_natCard hx ρ, E.rank_apply_eq_natCard hx σ,
    F.rank_apply_eq_natCard hx τ, SheafOfModules.GeneratingSections.equivOfIso_apply_I,
    SheafOfModules.GeneratingSections.biprod_I, Nat.card_sum]

/-- The rank of a tensor product is the product of the ranks of its factors. -/
@[simp]
theorem rank_tensor_apply (E F : FiniteLocallyFreeSheaf X) (x : X) :
    (E ⊗ F).rank x = E.rank x * F.rank x := by
  obtain ⟨W, hx, σ, τ, hσ, hI, hτ, hJ⟩ := exists_generatingSections_pair E F x
  -- The monoidal structure on sheaves of modules is stated over sheaves of commutative rings, and
  -- instance search does not recognize `X.ringCatSheaf.over W` as the restriction of `X.sheaf`.
  let _ : MonoidalCategory
      (_root_.SheafOfModules.{u} (X.ringCatSheaf.over W)) :=
    SheafOfModules.monoidalCategory (X.sheaf.over W)
  -- The basis of the free sheaf on `σ.I × τ.I`, transported to the restriction of the tensor
  -- product.
  let e : (E ⊗ F).obj.over W ≅
      _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) (σ.I × τ.I) :=
    (SheafOfModules.overFunctor X.ringCatSheaf W).mapIso
        (Functor.Monoidal.μIso (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X))
          E F).symm ≪≫
      SheafOfModules.overTensorIso E.obj F.obj W ≪≫
      tensorIso (asIso σ.π).symm (asIso τ.π).symm ≪≫ SheafOfModules.freeTensorFreeIso σ.I τ.I
  let ρ := SheafOfModules.GeneratingSections.equivOfIso e.symm
    (_root_.SheafOfModules.free.generatingSections (σ.I × τ.I))
  have : Finite ρ.I := by
    rw [SheafOfModules.GeneratingSections.equivOfIso_apply_I,
      _root_.SheafOfModules.free.generatingSections_I]
    infer_instance
  rw [(E ⊗ F).rank_apply_eq_natCard hx ρ, E.rank_apply_eq_natCard hx σ,
    F.rank_apply_eq_natCard hx τ, SheafOfModules.GeneratingSections.equivOfIso_apply_I,
    _root_.SheafOfModules.free.generatingSections_I, Nat.card_prod]

/-- The rank locus of `E` in rank `n`: the clopen set of points at which `E` has rank `n`. -/
def rankLocus (E : FiniteLocallyFreeSheaf X) (n : ℕ) : TopologicalSpace.Clopens X :=
  E.rank.fiberClopens n

/-- A point lies in the rank locus of `E` in rank `n` exactly when `E` has rank `n` there. -/
@[simp]
theorem mem_rankLocus {E : FiniteLocallyFreeSheaf X} {n : ℕ} {x : X} :
    x ∈ E.rankLocus n ↔ E.rank x = n :=
  LocallyConstant.mem_fiberClopens

/-- The loci `{rank E = a} ∩ {rank G = b}`, over all pairs `(a, b)`, cover `X`. -/
theorem iSup_toOpens_rankLocus_inf_toOpens_rankLocus (E G : FiniteLocallyFreeSheaf X) :
    ⨆ p : ℕ × ℕ, (E.rankLocus p.1).toOpens ⊓ (G.rankLocus p.2).toOpens = ⊤ :=
  top_unique fun x _ ↦ Opens.mem_iSup.2 ⟨(E.rank x, G.rank x), mem_rankLocus.2 rfl,
    mem_rankLocus.2 rfl⟩

end FiniteLocallyFreeSheaf

/-- An invertible sheaf has rank one at every point. -/
@[simp]
theorem InvertibleSheaf.rank_toFiniteLocallyFree_apply (L : InvertibleSheaf X) (x : X) :
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L).rank x = 1 := by
  obtain ⟨q, hq⟩ := L.property.exists_isInvertible
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff _ _).1 q.coversTop).exists_mem x
  have := hq.basisSubsingleton i
  rw [FiniteLocallyFreeSheaf.rank_apply_eq_natCard_of_obj_eq _ rfl hi (q.generators i)
    (hq.isLocallyFreeData.isIso i), Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, hq.basisNonempty i⟩

/-- An invertible sheaf on a nonempty scheme has rank one at a point and is therefore nonzero. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.not_isZero_of_isInvertible
    (M : X.Modules) [SheafOfModules.isInvertible X M] [Nonempty X] : ¬ IsZero M := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  let L : InvertibleSheaf X := ⟨M, inferInstance⟩
  have hrank := (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).mp h x
  rw [InvertibleSheaf.rank_toFiniteLocallyFree_apply] at hrank
  exact Nat.one_ne_zero hrank

/-- A finite locally free sheaf is invertible if and only if it has rank one at every point. -/
theorem FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one
    (E : FiniteLocallyFreeSheaf X) :
    SheafOfModules.isInvertible X E.obj ↔ ∀ x, E.rank x = 1 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · rw [E.rank_eq_of_iso (F := (InvertibleSheaf.toFiniteLocallyFree X).obj ⟨E.obj, h⟩)
      (Iso.refl _)]
    exact InvertibleSheaf.rank_toFiniteLocallyFree_apply _ x
  -- Around each point `x`, a finite basis of `E` has `E.rank x = 1` elements, so it trivializes
  -- `E` by the structure sheaf.
  choose U hU σ hσ _ using E.exists_generatingSections
  have hu (x : X) : Nonempty (Unique (σ x).I) :=
    (unique_iff_subsingleton_and_nonempty _).2 <| Nat.card_eq_one_iff_unique.1 <|
      (E.rank_apply_eq_natCard_of_obj_eq rfl (hU x) (σ x) (hσ x)).symm.trans (h x)
  -- The free sheaf on the one-element basis is the coproduct of a single copy of the unit. The
  -- `IsIso` hypothesis is passed explicitly: against the expected type, phrased with the
  -- structure sheaf of the slice, instance search does not find it.
  exact (SheafOfModules.LocalTrivializations.ofForallMem X U hU fun x ↦
    letI := (hu x).some
    (Limits.coproductUniqueIso fun _ : (σ x).I ↦ _root_.SheafOfModules.unit _).symm ≪≫
      @asIso _ _ _ _ (σ x).π (hσ x)).isInvertible

end

end AlgebraicGeometry

end TauCeti
