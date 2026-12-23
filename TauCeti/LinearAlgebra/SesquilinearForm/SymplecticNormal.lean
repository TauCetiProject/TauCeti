/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Symplectic normal spaces of forms with values in a module

Let `B : V → V → Q` be a reflexive bilinear map with values in a module `Q`, and let `W` be a
subspace of `V`. Its orthogonal `W^⊥ = {v | ∀ w ∈ W, B w v = 0}` is `Submodule.orthogonalBilin`.
The **symplectic normal space** of `W` is the quotient `W^⊥ ⧸ (W ∩ W^⊥)`
(`LinearMap.SymplecticNormal B W`). Since `B` is reflexive, it descends to a `Q`-valued form on
this quotient, `[u], [v] ↦ B u v` (`LinearMap.IsRefl.symplecticNormalForm`), alternating when `B`
is. For an isotropic subspace, `W ≤ W^⊥`, this is the quotient `W^⊥ ⧸ W`.

A submodule `L` of `V` gives the submodule `(L ∩ W^⊥ + W ∩ W^⊥) ⧸ (W ∩ W^⊥)` of the symplectic
normal space, the image of `L ∩ W^⊥` (`LinearMap.symplecticNormalSubmodule B W L`). The class of
`u ∈ W^⊥` lies in it exactly when `u ∈ L + W ∩ W^⊥`
(`LinearMap.mk_mem_symplecticNormalSubmodule_iff`), and it is isotropic for the induced form
when `L` is isotropic (`LinearMap.IsRefl.symplecticNormalSubmodule_le_orthogonalBilin`). This is
how Lagrangians are reduced along an isotropic subspace. If an isotropic `W` contains `A ∩ C` and
is spanned by its intersections with `A` and `C`, the images of `A` and `C` are disjoint
(`LinearMap.disjoint_symplecticNormalSubmodule`); if moreover `A` and `C` are isotropic and
`W^⊥ ⊆ A + C`, they also span it (`LinearMap.codisjoint_symplecticNormalSubmodule`), so they are
complementary.

The preimage of the image of `L` under the quotient projection, viewed in `V`, is
`(L ∩ W^⊥) + (W ∩ W^⊥)` (`LinearMap.map_comap_symplecticNormalSubmodule`).
If `W ≤ L ≤ W^⊥`, this preimage is `L` (`LinearMap.map_comap_symplecticNormalSubmodule_of_le`).
Conversely, reducing the preimage of any quotient submodule recovers that submodule
(`LinearMap.symplecticNormalSubmodule_map_comap`). When `W ≤ W^⊥`, every such preimage contains
`W` (`LinearMap.le_map_comap_symplecticNormal`), and over a field the preimage of a
finite-dimensional `U` has dimension `dim U + dim W` when `W` is finite-dimensional
(`LinearMap.finrank_map_comap_symplecticNormal`). For `W ≤ L ≤ W^⊥`, reduction by `W` lowers
the dimension of the intersection of any `Z` with `L` by `dim (Z ∩ W)`
(`LinearMap.finrank_symplecticNormalSubmodule_inf_add_finrank_inf`). The quotient is zero exactly
when `W^⊥ ≤ W` (`LinearMap.subsingleton_symplecticNormal_iff_orthogonalBilin_le`).

The main case is that of a line: `Q` is one-dimensional and `B` is nondegenerate, in the sense
that `v ↦ B v` is injective. This is the shape of the Levi form `ξ × ξ → TM ⧸ ξ` of a contact
structure, whose values lie in the contact line rather than in the scalars. Then:

* the induced form on the symplectic normal space is again nondegenerate
  (`LinearMap.IsRefl.injective_symplecticNormalForm`), and identifying `Q` with the scalars by any
  nonzero functional makes it a nondegenerate bilinear form
  (`LinearMap.IsRefl.nondegenerate_compr₂_symplecticNormalForm`);
* for every `W`, `dim (W^⊥ ⧸ (W ∩ W^⊥)) + dim (W ∩ W^⊥) + dim W = dim V`
  (`LinearMap.finrank_symplecticNormal_add_finrank_inf_add_finrank`); for an isotropic `W` this
  reads `dim (W^⊥ ⧸ W) + 2 dim W = dim V`
  (`LinearMap.finrank_symplecticNormal_add_two_mul_finrank`), so the symplectic normal space is
  zero exactly when `W` has half the dimension of `V`
  (`LinearMap.subsingleton_symplecticNormal_iff`).

For any scalar-valued bilinear form `B` on a finite-dimensional space `V`, the dimension
formula with the correction for degeneracy is
`dim (W^⊥ ⧸ (W ∩ W^⊥)) + dim (W ∩ W^⊥) + dim W = dim V + dim (W ∩ ker B)`
(`LinearMap.finrank_symplecticNormal_add_finrank_inf_add_finrank_eq_finrank_add_finrank_inf_ker`).
If `W ≤ W^⊥` and `W ∩ ker B = 0`, this gives `dim (W^⊥ ⧸ W) = dim V - 2 dim W`
(`LinearMap.finrank_symplecticNormal`).

The construction is functorial. A linear equivalence `e : V ≃ V'` carrying `W` onto `W'` and `B`
to `B'` up to an injective linear map `eQ : Q → Q'` of the value modules,
`B' (e u) (e v) = eQ (B u v)`, carries orthogonals to orthogonals
(`LinearEquiv.map_orthogonalBilin`), so it induces the linear equivalence `[u] ↦ [e u]` of
symplectic normal spaces (`LinearMap.symplecticNormalCongr`), which carries the induced form of `B`
to that of `B'` up to `eQ` (`LinearMap.IsRefl.symplecticNormalForm_symplecticNormalCongr`) and is
compatible with identities, composition and inverses.

At the other extreme from isotropic subspaces, if `W` meets its orthogonal only in zero, the
symplectic normal space is the orthogonal `W^⊥` itself
(`LinearMap.symplecticNormalEquivOfDisjoint`), with the restriction of `B` as its form
(`LinearMap.IsRefl.symplecticNormalForm_eq_of_disjoint`).
In particular the symplectic normal space of the zero subspace is `V` with the form `B`
(`LinearMap.symplecticNormalEquivOfEqBot`, `LinearMap.IsRefl.symplecticNormalForm_eq_of_eq_bot`):
the conformal symplectic normal space of a point of a contact manifold is the whole contact
hyperplane, with its Levi form.

For a scalar-valued symplectic form `ω` the same quotient appears in linear reduction as the
reduced space `TauCeti.SymplecticForm.ReducedSpace ω (ω.orthogonal W)`, written there as the
quotient of `W^ω` by the kernel of the restricted form. The module-valued version is the one
needed for the conformal symplectic normal spaces of isotropic submanifolds of contact manifolds,
whose Levi form takes values in the contact line: a contact structure need not have a global
defining form.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the conformal symplectic normal bundle of an isotropic submanifold).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128 (the symplectic normal bundle `TN^ω ⧸ TN` of an isotropic
  submanifold).
-/

public section

noncomputable section

open Module

namespace LinearMap

section CommRing

variable {K V Q : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]
  {B : V →ₗ[K] V →ₗ[K] Q} {W : Submodule K V}

variable (B W) in
/-- The **symplectic normal space** `W^⊥ ⧸ (W ∩ W^⊥)` of a subspace `W` for a bilinear map `B`,
where `W^⊥ = {v | ∀ w ∈ W, B w v = 0}` is the orthogonal `Submodule.orthogonalBilin`. For an
isotropic `W` this is `W^⊥ ⧸ W`. -/
abbrev SymplecticNormal : Type _ :=
  W.orthogonalBilin B ⧸ W.comap (W.orthogonalBilin B).subtype

/-- The symplectic normal space vanishes exactly when the orthogonal is contained in `W`. -/
theorem subsingleton_symplecticNormal_iff_orthogonalBilin_le :
    Subsingleton (SymplecticNormal B W) ↔ W.orthogonalBilin B ≤ W :=
  Submodule.Subquotient.subsingleton_iff

/-- The intersection of `W` with its orthogonal pairs to zero with the whole orthogonal: this is
what lets a reflexive form descend to the symplectic normal space. -/
private theorem comap_le_ker_domRestrict₁₂ :
    W.comap (W.orthogonalBilin B).subtype ≤
      LinearMap.ker (B.domRestrict₁₂ (W.orthogonalBilin B) (W.orthogonalBilin B)) :=
  fun w hw ↦ LinearMap.mem_ker.2 <| LinearMap.ext fun u ↦ u.property w hw

variable (W) in
/-- The form `[u], [v] ↦ B u v` induced by a reflexive bilinear map `B` on the symplectic normal
space `W^⊥ ⧸ (W ∩ W^⊥)` of a subspace `W`. -/
def IsRefl.symplecticNormalForm (hB : B.IsRefl) :
    SymplecticNormal B W →ₗ[K] SymplecticNormal B W →ₗ[K] Q :=
  IsRefl.liftQ₂ (B.domRestrict₁₂ _ _) _ (hB.domRestrict _) comap_le_ker_domRestrict₁₂

/-- The defining formula `[u], [v] ↦ B u v` of the form on the symplectic normal space. -/
@[simp]
theorem IsRefl.symplecticNormalForm_mk (hB : B.IsRefl) (u v : W.orthogonalBilin B) :
    hB.symplecticNormalForm W (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = B u v :=
  (rfl)

/-- The form induced on the symplectic normal space by a reflexive form is reflexive. -/
theorem IsRefl.isRefl_symplecticNormalForm (hB : B.IsRefl) :
    (hB.symplecticNormalForm W).IsRefl := by
  intro x y
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    induction y using Submodule.Quotient.induction_on with
    | H v => exact hB u v

/-- The form induced on the symplectic normal space by an alternating form is alternating. -/
theorem IsAlt.isAlt_symplecticNormalForm (hB : B.IsAlt) :
    (hB.isRefl.symplecticNormalForm W).IsAlt := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H u => simpa using hB u

/-- If the double orthogonal of `W` is `W`, the form induced on its symplectic normal
space has trivial left kernel. -/
theorem IsRefl.injective_symplecticNormalForm_of_orthogonalBilin_orthogonalBilin_eq (hB : B.IsRefl)
    (hW : (W.orthogonalBilin B).orthogonalBilin B = W) :
    Function.Injective (hB.symplecticNormalForm W) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    -- `u` pairs to zero with `W^⊥`, so it lies in `W^⊥⊥ = W`.
    have hu : (u : V) ∈ (W.orthogonalBilin B).orthogonalBilin B := fun v hv ↦ by
      have := LinearMap.congr_fun hx (Submodule.Quotient.mk ⟨v, hv⟩)
      simp only [symplecticNormalForm_mk, LinearMap.zero_apply] at this
      exact hB _ _ this
    simpa only [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, hW]
      using hu

/-! ### Images of submodules -/

section Submodule

variable (B W) in
/-- The image of `L ∩ W^⊥` in the symplectic normal space `W^⊥ ⧸ (W ∩ W^⊥)` of `W`, that is,
`(L ∩ W^⊥ + W ∩ W^⊥) ⧸ (W ∩ W^⊥)`. For an isotropic `W` this is the reduction of `L` along `W`. -/
def symplecticNormalSubmodule (L : Submodule K V) : Submodule K (SymplecticNormal B W) :=
  (L.comap (W.orthogonalBilin B).subtype).map (W.comap (W.orthogonalBilin B).subtype).mkQ

variable {L : Submodule K V}

/-- The image of `L` consists of the classes of the vectors of `L ∩ W^⊥`. -/
theorem mem_symplecticNormalSubmodule {x : SymplecticNormal B W} :
    x ∈ symplecticNormalSubmodule B W L ↔
      ∃ u : W.orthogonalBilin B, (u : V) ∈ L ∧ Submodule.Quotient.mk u = x :=
  Submodule.mem_map

/-- The class of a vector of `L ∩ W^⊥` lies in the image of `L`. -/
theorem mk_mem_symplecticNormalSubmodule {u : W.orthogonalBilin B} (hu : (u : V) ∈ L) :
    Submodule.Quotient.mk u ∈ symplecticNormalSubmodule B W L :=
  ⟨u, hu, rfl⟩

/-- The class of `u ∈ W^⊥` lies in the image of `L` exactly when `u ∈ L + W ∩ W^⊥`. -/
theorem mk_mem_symplecticNormalSubmodule_iff {u : W.orthogonalBilin B} :
    Submodule.Quotient.mk u ∈ symplecticNormalSubmodule B W L ↔
      (u : V) ∈ L ⊔ W ⊓ W.orthogonalBilin B := by
  constructor
  · rintro ⟨v, hv, huv⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap] at huv
    have hvu : (u : V) - v ∈ W := by simpa using neg_mem huv
    rw [← add_sub_cancel (v : V) u]
    exact Submodule.add_mem_sup hv ⟨hvu, (u - v).property⟩
  · intro hu
    obtain ⟨l, hl, n, hn, hln⟩ := Submodule.mem_sup.mp hu
    have hl' : l = (u : V) - n := eq_sub_of_add_eq hln
    refine ⟨⟨l, hl' ▸ sub_mem u.property hn.2⟩, hl, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap]
    simpa [hl'] using neg_mem hn.1

/-- For an isotropic `W`, the class of `u ∈ W^⊥` lies in the image of `L` exactly when
`u ∈ L + W`. -/
theorem mk_mem_symplecticNormalSubmodule_iff_of_le (hW : W ≤ W.orthogonalBilin B)
    {u : W.orthogonalBilin B} :
    Submodule.Quotient.mk u ∈ symplecticNormalSubmodule B W L ↔ (u : V) ∈ L ⊔ W := by
  rw [mk_mem_symplecticNormalSubmodule_iff, inf_eq_left.mpr hW]

/-- The image of an isotropic submodule in the symplectic normal space is isotropic for the
induced form. -/
theorem IsRefl.symplecticNormalSubmodule_le_orthogonalBilin (hB : B.IsRefl)
    (hL : L ≤ L.orthogonalBilin B) :
    symplecticNormalSubmodule B W L ≤
      (symplecticNormalSubmodule B W L).orthogonalBilin (hB.symplecticNormalForm W) := by
  rintro _ ⟨v, hv, rfl⟩ _ ⟨u, hu, rfl⟩
  exact hL hv u hu

variable {A C : Submodule K V}

/-- **Reduced pairs are disjoint.** Let `W` be isotropic, containing `A ∩ C` and spanned by its
intersections with `A` and `C`. Then the images of `A` and `C` in the symplectic normal space
`W^⊥ ⧸ W` are disjoint. -/
theorem disjoint_symplecticNormalSubmodule (hW : W ≤ W.orthogonalBilin B) (hAC : A ⊓ C ≤ W)
    (hdec : W ≤ A ⊓ W ⊔ C ⊓ W) :
    Disjoint (symplecticNormalSubmodule B W A) (symplecticNormalSubmodule B W C) := by
  rw [Submodule.disjoint_def]
  intro x hxA hxC
  induction x using Submodule.Quotient.induction_on with
  | H u =>
  rw [mk_mem_symplecticNormalSubmodule_iff_of_le hW] at hxA hxC
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
  obtain ⟨a, ha, r, hr, hu⟩ := Submodule.mem_sup.mp hxA
  obtain ⟨c, hc, s, hs, hu'⟩ := Submodule.mem_sup.mp hxC
  -- `a - c = s - r ∈ W` splits as `a₁ + c₁` with `a₁ ∈ A ∩ W` and `c₁ ∈ C ∩ W`, and then
  -- `a - a₁ = c + c₁` lies in `A ∩ C ⊆ W`.
  obtain ⟨a₁, ha₁, c₁, hc₁, h₁⟩ := Submodule.mem_sup.mp (hdec (sub_mem hs hr))
  have hac : a - a₁ = c + c₁ := by linear_combination (norm := module) hu - hu' - h₁
  have hW' : a - a₁ ∈ W := hAC ⟨sub_mem ha ha₁.1, hac ▸ add_mem hc hc₁.1⟩
  have hu'' : (u : V) = a - a₁ + a₁ + r := by rw [sub_add_cancel, hu]
  rw [hu'']
  exact add_mem (add_mem hW' ha₁.2) hr

/-- **Reduced pairs span.** Let `A` and `C` be isotropic, `W` spanned by its intersections with
`A` and `C`, and `W^⊥ ⊆ A + C`. Then the images of `A` and `C` span the symplectic normal space of
`W`. -/
theorem codisjoint_symplecticNormalSubmodule (hA : A ≤ A.orthogonalBilin B)
    (hC : C ≤ C.orthogonalBilin B) (hdec : W ≤ A ⊓ W ⊔ C ⊓ W)
    (hspan : W.orthogonalBilin B ≤ A ⊔ C) :
    Codisjoint (symplecticNormalSubmodule B W A) (symplecticNormalSubmodule B W C) := by
  rw [codisjoint_iff, eq_top_iff]
  rintro x -
  induction x using Submodule.Quotient.induction_on with
  | H u =>
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp (hspan u.property)
  -- The `A`-component `a` of `u` is orthogonal to `W`: it pairs trivially with `A ∩ W` because
  -- `A` is isotropic, and with `w ∈ C ∩ W` as `B w a = B w u - B w c = 0`.
  have haW : a ∈ W.orthogonalBilin B := by
    rw [Submodule.mem_orthogonalBilin]
    intro w hw
    obtain ⟨wa, hwa, wc, hwc, rfl⟩ := Submodule.mem_sup.mp (hdec hw)
    have h1 : B wa a = 0 := hA ha wa hwa.1
    have h2 : B wc c = 0 := hC hc wc hwc.1
    have h3 : B wc (a + c) = 0 := hac ▸ u.property wc hwc.2
    rw [map_add, LinearMap.add_apply, h1, zero_add]
    rwa [map_add, h2, add_zero] at h3
  have hc' : c = u - a := by rw [← hac, add_sub_cancel_left]
  have hcW : c ∈ W.orthogonalBilin B := hc' ▸ sub_mem u.property haW
  have hmk : (Submodule.Quotient.mk u : SymplecticNormal B W) =
      Submodule.Quotient.mk ⟨a, haW⟩ + Submodule.Quotient.mk ⟨c, hcW⟩ := by
    rw [← Submodule.Quotient.mk_add]
    congr 1
    exact Subtype.ext hac.symm
  rw [hmk]
  exact Submodule.add_mem_sup (mk_mem_symplecticNormalSubmodule ha)
    (mk_mem_symplecticNormalSubmodule hc)

end Submodule

section Reduction

variable (B) (X : Submodule K V)

/-- The reduced subspace is the quotient image of the pullback of `W` to the orthogonal of `X`. -/
theorem symplecticNormalSubmodule_eq_map (W : Submodule K V) :
    B.symplecticNormalSubmodule X W =
      (W.comap (X.orthogonalBilin B).subtype).map (X.comap (X.orthogonalBilin B).subtype).mkQ :=
  (rfl)

/-- The reduction of a Noetherian submodule is finitely generated. In particular, reduction
preserves finite dimensionality even when the ambient space is infinite-dimensional. -/
instance instFiniteSymplecticNormalSubmodule [IsNoetherian K W] :
    Module.Finite K (B.symplecticNormalSubmodule X W) := by
  have : Module.Finite K (W.comap (X.orthogonalBilin B).subtype) :=
    Module.Finite.of_injective ((X.orthogonalBilin B).subtype.restrict (q := W) fun _ hx ↦ hx)
      ((injective_restrict_iff _).mpr (by simp))
  rw [symplecticNormalSubmodule_eq_map]
  exact Module.Finite.map _ _

/-- Reduction by `X` preserves a sum if the second summand lies in `Xᗮ`. -/
theorem symplecticNormalSubmodule_sup_of_le_orthogonalBilin {B : V →ₗ[K] V →ₗ[K] Q}
    {X Y W : Submodule K V} (hY : Y ≤ X.orthogonalBilin B) :
    B.symplecticNormalSubmodule X (W ⊔ Y) =
      B.symplecticNormalSubmodule X W ⊔ B.symplecticNormalSubmodule X Y := by
  have h : Y ≤ range (X.orthogonalBilin B).subtype := by rwa [Submodule.range_subtype]
  rw [sup_comm W Y, sup_comm (B.symplecticNormalSubmodule X W)]
  simp only [symplecticNormalSubmodule_eq_map, Submodule.comap_sup_eq_of_le_range h,
    Submodule.map_sup]

/-- In the original space the preimage of the reduced subspace is
`(W ∩ Xᗮ) + (X ∩ Xᗮ)`. When `X ≤ Xᗮ`, this is `(W ∩ Xᗮ) + X`. -/
theorem map_comap_symplecticNormalSubmodule (W : Submodule K V) :
    ((B.symplecticNormalSubmodule X W).comap
      (X.comap (X.orthogonalBilin B).subtype).mkQ).map
        (X.orthogonalBilin B).subtype =
      (W ⊓ X.orthogonalBilin B) ⊔ (X ⊓ X.orthogonalBilin B) := by
  rw [symplecticNormalSubmodule, Submodule.comap_map_mkQ, Submodule.map_sup]
  simp only [Submodule.map_comap_subtype, inf_comm, sup_comm]

/-- If `X ≤ Xᗮ`, the pullback of any submodule of the orthogonal quotient contains `X`. -/
theorem le_map_comap_symplecticNormal {B : V →ₗ[K] V →ₗ[K] Q} {X : Submodule K V}
    (hX : X ≤ X.orthogonalBilin B) (U : Submodule K (B.SymplecticNormal X)) :
    X ≤ (U.comap (X.comap (X.orthogonalBilin B).subtype).mkQ).map
      (X.orthogonalBilin B).subtype := by
  simpa only [Submodule.map_comap_subtype, inf_eq_right.mpr hX] using
    Submodule.map_mono (f := (X.orthogonalBilin B).subtype)
      (Submodule.le_comap_mkQ (X.comap (X.orthogonalBilin B).subtype) U)

/-- If `X ≤ W ≤ Xᗮ`, reduction is the ordinary quotient `W / X`, characterized by
its preimage in the original space. -/
theorem map_comap_symplecticNormalSubmodule_of_le {B : V →ₗ[K] V →ₗ[K] Q} {X W : Submodule K V}
    (hXW : X ≤ W) (hWX : W ≤ X.orthogonalBilin B) :
    ((B.symplecticNormalSubmodule X W).comap
      (X.comap (X.orthogonalBilin B).subtype).mkQ).map
        (X.orthogonalBilin B).subtype = W := by
  rw [map_comap_symplecticNormalSubmodule, inf_eq_left.mpr hWX,
    sup_eq_left.mpr (inf_le_left.trans hXW)]

-- Simplify the outer preimage before comap_bot changes the quotient presentation.
/-- Reduction by zero is the identity, read through the quotient preimage. -/
@[simp↓]
theorem map_comap_symplecticNormalSubmodule_bot (W : Submodule K V) :
    ((B.symplecticNormalSubmodule ⊥ W).comap
      ((⊥ : Submodule K V).comap
        ((⊥ : Submodule K V).orthogonalBilin B).subtype).mkQ).map
        ((⊥ : Submodule K V).orthogonalBilin B).subtype = W := by
  exact map_comap_symplecticNormalSubmodule_of_le bot_le (by simp)

/-- Reducing the pullback of any quotient submodule recovers that submodule. -/
@[simp]
theorem symplecticNormalSubmodule_map_comap (U : Submodule K (B.SymplecticNormal X)) :
    B.symplecticNormalSubmodule X
      ((U.comap (X.comap (X.orthogonalBilin B).subtype).mkQ).map
        (X.orthogonalBilin B).subtype) = U := by
  rw [symplecticNormalSubmodule,
    Submodule.comap_map_eq_of_injective (X.orthogonalBilin B).subtype_injective,
    Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)]

end Reduction

/-! ### Functoriality -/

section Congr

variable {V' Q' V'' Q'' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup Q'] [Module K Q']
  [AddCommGroup V''] [Module K V''] [AddCommGroup Q''] [Module K Q'']
  {B' : V' →ₗ[K] V' →ₗ[K] Q'} {B'' : V'' →ₗ[K] V'' →ₗ[K] Q''} {W' : Submodule K V'}
  {W'' : Submodule K V''}

/-- **Orthogonals are natural.** A linear equivalence `e : V ≃ V'` that carries `B` to `B'` up
to an injective linear map `eQ` of the value modules, `B' (e u) (e v) = eQ (B u v)`, carries the
orthogonal of `W` for `B` onto the orthogonal of `e(W)` for `B'`. -/
theorem _root_.LinearEquiv.map_orthogonalBilin (e : V ≃ₗ[K] V') {eQ : Q →ₗ[K] Q'}
    (heQ : Function.Injective eQ) (he : ∀ u v, B' (e u) (e v) = eQ (B u v))
    (W : Submodule K V) :
    (W.orthogonalBilin B).map (e : V →ₗ[K] V') = (W.map (e : V →ₗ[K] V')).orthogonalBilin B' := by
  ext y
  obtain ⟨v, rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_orthogonalBilin,
    Submodule.mem_orthogonalBilin]
  refine ⟨fun h _ hw' ↦ ?_, fun h w hw ↦ heQ ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hw'
    rw [LinearEquiv.coe_toLinearMap, he, h w hw, map_zero]
  · rw [← he, map_zero]
    exact h _ (Submodule.mem_map_of_mem hw)

variable (B B') in
/-- A linear equivalence `e : V ≃ V'` carrying `W` onto `W'` and the orthogonal `W^⊥` of `W` for
`B` onto the orthogonal `W'^⊥` of `W'` for `B'` induces the linear equivalence `[u] ↦ [e u]` of
symplectic normal spaces `W^⊥ ⧸ (W ∩ W^⊥) ≃ W'^⊥ ⧸ (W' ∩ W'^⊥)`. When `e` carries `B` to `B'` up
to an injective map of the value modules, the second condition follows from the first
(`LinearEquiv.map_orthogonalBilin`), and the equivalence carries the induced forms to each other
(`LinearMap.IsRefl.symplecticNormalForm_symplecticNormalCongr`). -/
def symplecticNormalCongr (e : V ≃ₗ[K] V') (hW : W.map (e : V →ₗ[K] V') = W')
    (hWB : (W.orthogonalBilin B).map (e : V →ₗ[K] V') = W'.orthogonalBilin B') :
    SymplecticNormal B W ≃ₗ[K] SymplecticNormal B' W' :=
  Submodule.Quotient.equiv _ _ (e.ofSubmodules _ _ hWB) (e.map_comap_subtype_ofSubmodules hWB hW)

/-- The induced map of symplectic normal spaces is `[u] ↦ [e u]`. -/
@[simp]
theorem symplecticNormalCongr_mk (e : V ≃ₗ[K] V') (hW : W.map (e : V →ₗ[K] V') = W')
    (hWB : (W.orthogonalBilin B).map (e : V →ₗ[K] V') = W'.orthogonalBilin B')
    (u : W.orthogonalBilin B) :
    symplecticNormalCongr B B' e hW hWB (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk ⟨e u, hWB ▸ Submodule.mem_map_of_mem u.property⟩ :=
  (rfl)

/-- The induced map of symplectic normal spaces carries the image of `L` to the image of `e L`. -/
theorem map_symplecticNormalSubmodule (e : V ≃ₗ[K] V') (hW : W.map (e : V →ₗ[K] V') = W')
    (hWB : (W.orthogonalBilin B).map (e : V →ₗ[K] V') = W'.orthogonalBilin B')
    (L : Submodule K V) :
    (symplecticNormalSubmodule B W L).map (symplecticNormalCongr B B' e hW hWB : _ →ₗ[K] _) =
      symplecticNormalSubmodule B' W' (L.map (e : V →ₗ[K] V')) := by
  ext x
  constructor
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_symplecticNormalSubmodule.mp hy
    exact mk_mem_symplecticNormalSubmodule (Submodule.mem_map_of_mem hu)
  · intro hx
    obtain ⟨u', hu', rfl⟩ := mem_symplecticNormalSubmodule.mp hx
    obtain ⟨v, hv, hvu⟩ := Submodule.mem_map.mp hu'
    -- `v` lies in `W^⊥` because its image `u'` lies in `W'^⊥ = e (W^⊥)`.
    have hu'W : (u' : V') ∈ (W.orthogonalBilin B).map (e : V →ₗ[K] V') := by
      rw [hWB]
      exact u'.property
    obtain ⟨w, hw, hwu⟩ := Submodule.mem_map.mp hu'W
    have hwv : w = v := e.injective (hwu.trans hvu.symm)
    refine ⟨Submodule.Quotient.mk ⟨w, hw⟩, mk_mem_symplecticNormalSubmodule (hwv ▸ hv), ?_⟩
    rw [LinearEquiv.coe_toLinearMap, symplecticNormalCongr_mk]
    exact congrArg _ (Subtype.ext hwu)

/-- **The induced map of symplectic normal spaces is conformal.** If `e` carries `B` to `B'` up to
the linear map `eQ` of the value modules, `B' (e u) (e v) = eQ (B u v)`, then the induced map of
symplectic normal spaces carries the induced form of `B` to that of `B'` up to `eQ`. -/
theorem IsRefl.symplecticNormalForm_symplecticNormalCongr (hB : B.IsRefl) (hB' : B'.IsRefl)
    {e : V ≃ₗ[K] V'} {eQ : Q →ₗ[K] Q'} (he : ∀ u v, B' (e u) (e v) = eQ (B u v))
    (hW : W.map (e : V →ₗ[K] V') = W')
    (hWB : (W.orthogonalBilin B).map (e : V →ₗ[K] V') = W'.orthogonalBilin B')
    (x y : SymplecticNormal B W) :
    hB'.symplecticNormalForm W' (symplecticNormalCongr B B' e hW hWB x)
        (symplecticNormalCongr B B' e hW hWB y) =
      eQ (hB.symplecticNormalForm W x y) := by
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    induction y using Submodule.Quotient.induction_on with
    | H v => simp [he]

/-- The identity induces the identity of symplectic normal spaces. -/
@[simp]
theorem symplecticNormalCongr_refl (hW : W.map (LinearEquiv.refl K V : V →ₗ[K] V) = W)
    (hWB : (W.orthogonalBilin B).map (LinearEquiv.refl K V : V →ₗ[K] V) = W.orthogonalBilin B) :
    symplecticNormalCongr B B (LinearEquiv.refl K V) hW hWB = LinearEquiv.refl K _ := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H u => simp

/-- The map of symplectic normal spaces induced by a composite is the composite of the induced
maps. -/
theorem symplecticNormalCongr_trans {e : V ≃ₗ[K] V'} {e' : V' ≃ₗ[K] V''}
    (hW : W.map (e : V →ₗ[K] V') = W')
    (hWB : (W.orthogonalBilin B).map (e : V →ₗ[K] V') = W'.orthogonalBilin B')
    (hW' : W'.map (e' : V' →ₗ[K] V'') = W'')
    (hWB' : (W'.orthogonalBilin B').map (e' : V' →ₗ[K] V'') = W''.orthogonalBilin B'')
    (hW'' : W.map ((e.trans e' : V ≃ₗ[K] V'') : V →ₗ[K] V'') = W'')
    (hWB'' : (W.orthogonalBilin B).map ((e.trans e' : V ≃ₗ[K] V'') : V →ₗ[K] V'') =
      W''.orthogonalBilin B'') :
    symplecticNormalCongr B B'' (e.trans e') hW'' hWB'' =
      (symplecticNormalCongr B B' e hW hWB).trans (symplecticNormalCongr B' B'' e' hW' hWB') := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H u => simp

/-- The map of symplectic normal spaces induced by an inverse is the inverse of the induced
map. -/
theorem symplecticNormalCongr_symm {e : V ≃ₗ[K] V'} (hW : W.map (e : V →ₗ[K] V') = W')
    (hWB : (W.orthogonalBilin B).map (e : V →ₗ[K] V') = W'.orthogonalBilin B')
    (hW' : W'.map (e.symm : V' →ₗ[K] V) = W)
    (hWB' : (W'.orthogonalBilin B').map (e.symm : V' →ₗ[K] V) = W.orthogonalBilin B) :
    symplecticNormalCongr B' B e.symm hW' hWB' = (symplecticNormalCongr B B' e hW hWB).symm := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    rw [LinearEquiv.eq_symm_apply, symplecticNormalCongr_mk, symplecticNormalCongr_mk]
    congr 1
    ext
    simp

end Congr

/-! ### Subspaces meeting their orthogonal trivially -/

section Disjoint

/-- **The symplectic normal space of a subspace meeting its orthogonal trivially is the
orthogonal.** If `W ∩ W^⊥ = 0`, the quotient `W^⊥ ⧸ (W ∩ W^⊥)` is `W^⊥` itself, `[u] ↦ u`. -/
def symplecticNormalEquivOfDisjoint (hW : Disjoint W (W.orthogonalBilin B)) :
    SymplecticNormal B W ≃ₗ[K] W.orthogonalBilin B :=
  Submodule.quotEquivOfEqBot _ (Submodule.disjoint_iff_comap_eq_bot.1 hW.symm)

/-- The identification of `W^⊥ ⧸ (W ∩ W^⊥)` with `W^⊥` sends the class of `u` to `u`. -/
@[simp]
theorem symplecticNormalEquivOfDisjoint_mk (hW : Disjoint W (W.orthogonalBilin B))
    (u : W.orthogonalBilin B) :
    symplecticNormalEquivOfDisjoint hW (Submodule.Quotient.mk u) = u :=
  Submodule.quotEquivOfEqBot_apply_mk _ _ u

/-- The inverse identification sends `u ∈ W^⊥` to its class. -/
@[simp]
theorem symplecticNormalEquivOfDisjoint_symm_apply (hW : Disjoint W (W.orthogonalBilin B))
    (u : W.orthogonalBilin B) :
    (symplecticNormalEquivOfDisjoint hW).symm u = Submodule.Quotient.mk u :=
  Submodule.quotEquivOfEqBot_symm_apply _ _ u

/-- If `W ∩ W^⊥ = 0`, the form induced on the symplectic normal space is the restriction of `B`
to `W^⊥`, through `LinearMap.symplecticNormalEquivOfDisjoint`. -/
theorem IsRefl.symplecticNormalForm_eq_of_disjoint (hB : B.IsRefl)
    (hW : Disjoint W (W.orthogonalBilin B)) (x y : SymplecticNormal B W) :
    hB.symplecticNormalForm W x y =
      B (symplecticNormalEquivOfDisjoint hW x) (symplecticNormalEquivOfDisjoint hW y) := by
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    induction y using Submodule.Quotient.induction_on with
    | H v => simp

/-- **The symplectic normal space of the zero subspace is the whole space.** For `W = 0`, the
quotient `W^⊥ ⧸ (W ∩ W^⊥)` is `V`, `[u] ↦ u`. -/
def symplecticNormalEquivOfEqBot (hW : W = ⊥) : SymplecticNormal B W ≃ₗ[K] V :=
  (symplecticNormalEquivOfDisjoint (hW ▸ disjoint_bot_left)).trans
    (LinearEquiv.ofTop _ (hW ▸ Submodule.orthogonalBilin_bot))

/-- For `W = 0`, the identification of the symplectic normal space with `V` sends the class of
`u` to `u`. -/
@[simp]
theorem symplecticNormalEquivOfEqBot_mk (hW : W = ⊥) (u : W.orthogonalBilin B) :
    symplecticNormalEquivOfEqBot hW (Submodule.Quotient.mk u) = (u : V) := by
  simp [symplecticNormalEquivOfEqBot]

/-- For `W = 0`, the inverse identification sends `v ∈ V` to its class. -/
@[simp]
theorem symplecticNormalEquivOfEqBot_symm_apply (hW : W = ⊥) (v : V) :
    (symplecticNormalEquivOfEqBot (B := B) hW).symm v =
      Submodule.Quotient.mk ⟨v, by simp [hW]⟩ :=
  (symplecticNormalEquivOfEqBot hW).symm_apply_eq.2 (by simp)

/-- For `W = 0`, the form induced on the symplectic normal space is `B` itself, through
`LinearMap.symplecticNormalEquivOfEqBot`. -/
theorem IsRefl.symplecticNormalForm_eq_of_eq_bot (hB : B.IsRefl) (hW : W = ⊥)
    (x y : SymplecticNormal B W) :
    hB.symplecticNormalForm W x y =
      B (symplecticNormalEquivOfEqBot hW x) (symplecticNormalEquivOfEqBot hW y) :=
  -- `LinearEquiv.ofTop` leaves the underlying vector unchanged, by definition.
  hB.symplecticNormalForm_eq_of_disjoint (hW ▸ disjoint_bot_left) x y

end Disjoint

end CommRing

section Field

variable {K V Q : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup Q] [Module K Q] {B : V →ₗ[K] V →ₗ[K] Q} {W : Submodule K V}

/-- **The induced form on the symplectic normal space is nondegenerate.** If the reflexive
bilinear map `B : V → Hom(V, Q)` is injective, `V` is finite-dimensional and `Q` is one-dimensional,
then the induced map on the symplectic normal space of any subspace `W` is injective. -/
theorem IsRefl.injective_symplecticNormalForm (hB : B.IsRefl) (hinj : Function.Injective B)
    (hQ : finrank K Q = 1) : Function.Injective (hB.symplecticNormalForm W) := by
  exact hB.injective_symplecticNormalForm_of_orthogonalBilin_orthogonalBilin_eq
    (hB.orthogonalBilin_orthogonalBilin_of_injective hinj hQ W)

/-- **Identifying the line with the scalars gives a nondegenerate form.** If the reflexive
bilinear map `B : V → Hom(V, Q)` is injective, `Q` is one-dimensional and `e : Q → K` is injective,
then `[u], [v] ↦ e (B u v)` is a nondegenerate bilinear form on the symplectic normal space of any
subspace `W`. -/
theorem IsRefl.nondegenerate_compr₂_symplecticNormalForm (hB : B.IsRefl)
    (hinj : Function.Injective B) (hQ : finrank K Q = 1) {e : Q →ₗ[K] K}
    (he : Function.Injective e) :
    BilinForm.Nondegenerate ((hB.symplecticNormalForm W).compr₂ e) := by
  refine (IsRefl.nondegenerate_iff_separatingLeft
    (hB.isRefl_symplecticNormalForm.compr₂_of_injective he)).2 fun x hx ↦
    hB.injective_symplecticNormalForm hinj hQ ?_
  rw [map_zero]
  ext y
  exact he (by simpa using hx (Submodule.Quotient.mk y))

/-- **The induced scalar form on the symplectic normal space is nondegenerate.** For a
nondegenerate reflexive bilinear form `ω`, the form induced on the symplectic normal space of any
subspace `W` is nondegenerate. -/
theorem IsRefl.nondegenerate_symplecticNormalForm {ω : V →ₗ[K] V →ₗ[K] K} (hω : ω.IsRefl)
    (hnd : ω.Nondegenerate) : BilinForm.Nondegenerate (hω.symplecticNormalForm W) := by
  have hinj : Function.Injective ω :=
    LinearMap.ker_eq_bot.mp (separatingLeft_iff_ker_eq_bot.mp hnd.1)
  simpa using hω.nondegenerate_compr₂_symplecticNormalForm (W := W) hinj (finrank_self K)
    (e := LinearMap.id) Function.injective_id

/-- In a finite-dimensional space with a scalar-valued bilinear form, the dimension of the
symplectic normal space satisfies the orthogonal dimension formula with the correction
`dim (W ∩ ker B)` for degeneracy. -/
theorem finrank_symplecticNormal_add_finrank_inf_add_finrank_eq_finrank_add_finrank_inf_ker
    (B : LinearMap.BilinForm K V) (W : Submodule K V) :
    finrank K (SymplecticNormal B W) + finrank K ↥(W ⊓ W.orthogonalBilin B) + finrank K W =
      finrank K V + finrank K ↥(W ⊓ B.ker) := by
  have hquot : finrank K (SymplecticNormal B W) +
      finrank K (W.comap (W.orthogonalBilin B).subtype) = finrank K (W.orthogonalBilin B) :=
    Submodule.finrank_quotient_add_finrank _
  rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm] at hquot
  have horth := BilinForm.finrank_add_finrank_orthogonal' (B := B) W
  rw [BilinForm.orthogonal] at horth
  omega

omit [FiniteDimensional K V] in
/-- If `X ≤ Xᗮ` and `X` is finite-dimensional, the pullback to `V` of a finite-dimensional subspace
`U` of the symplectic normal space of `X` has dimension `dim U + dim X`. -/
theorem finrank_map_comap_symplecticNormal {X : Submodule K V} [FiniteDimensional K X]
    (hX : X ≤ X.orthogonalBilin B) (U : Submodule K (B.SymplecticNormal X))
    [FiniteDimensional K U] :
    finrank K ((U.comap (X.comap (X.orthogonalBilin B).subtype).mkQ).map
      (X.orthogonalBilin B).subtype) = finrank K U + finrank K X := by
  have : FiniteDimensional K (ker (X.comap (X.orthogonalBilin B).subtype).mkQ) := by
    rw [Submodule.ker_mkQ]
    exact (Submodule.comapSubtypeEquivOfLe hX).symm.finiteDimensional
  rw [Submodule.finrank_map_subtype_eq, finrank_comap_of_surjective (Submodule.mkQ_surjective _),
    Submodule.ker_mkQ, (Submodule.comapSubtypeEquivOfLe hX).finrank_eq]

omit [FiniteDimensional K V] in
/-- Let `X ≤ W ≤ X^⊥` with `W` finite-dimensional. Reduction by `X` lowers the dimension of the
intersection of any `Z` with `W` by `dim (Z ∩ X)`: writing `Z'` and `W'` for the images of
`Z ∩ X^⊥` and `W` in `X^⊥ ⧸ X`, `dim (Z' ∩ W') + dim (Z ∩ X) = dim (Z ∩ W)`. -/
theorem finrank_symplecticNormalSubmodule_inf_add_finrank_inf {X : Submodule K V}
    [FiniteDimensional K W] (hXW : X ≤ W) (hWX : W ≤ X.orthogonalBilin B) (Z : Submodule K V) :
    finrank K ↥(B.symplecticNormalSubmodule X Z ⊓ B.symplecticNormalSubmodule X W) +
      finrank K ↥(Z ⊓ X) = finrank K ↥(Z ⊓ W) := by
  have hX : X ≤ X.orthogonalBilin B := hXW.trans hWX
  have : FiniteDimensional K X := Submodule.finiteDimensional_of_le hXW
  have : FiniteDimensional K
      ↥(B.symplecticNormalSubmodule X Z ⊓ B.symplecticNormalSubmodule X W) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have : FiniteDimensional K ↥(Z ⊓ W) := Submodule.finiteDimensional_of_le inf_le_right
  -- the preimage of `Z' ∩ W'` in `V` is `(Z ∩ W) + X`
  have hpre : ((B.symplecticNormalSubmodule X Z ⊓ B.symplecticNormalSubmodule X W).comap
      (X.comap (X.orthogonalBilin B).subtype).mkQ).map (X.orthogonalBilin B).subtype =
        Z ⊓ W ⊔ X := by
    rw [Submodule.comap_inf, Submodule.map_inf _ (Submodule.injective_subtype _),
      map_comap_symplecticNormalSubmodule, map_comap_symplecticNormalSubmodule_of_le hXW hWX]
    simp only [inf_eq_left.mpr hX]
    calc (Z ⊓ X.orthogonalBilin B ⊔ X) ⊓ W = X ⊔ Z ⊓ X.orthogonalBilin B ⊓ W := by
          rw [sup_comm, sup_inf_assoc_of_le _ hXW]
      _ = Z ⊓ W ⊔ X := by rw [inf_assoc, inf_eq_right.mpr hWX, sup_comm]
  have hZWX : Z ⊓ W ⊓ X = Z ⊓ X := by rw [inf_assoc, inf_eq_right.mpr hXW]
  have hfin := finrank_map_comap_symplecticNormal hX
    (B.symplecticNormalSubmodule X Z ⊓ B.symplecticNormalSubmodule X W)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Z ⊓ W) X
  rw [hpre] at hfin
  rw [hZWX] at hsup
  omega

variable (W) in
/-- **Dimension of the symplectic normal space.** If `V` is finite-dimensional, the bilinear map
`B : V → Hom(V, Q)` is injective and `Q` is one-dimensional, then for every subspace `W`,
`dim (W^⊥ ⧸ (W ∩ W^⊥)) + dim (W ∩ W^⊥) + dim W = dim V`. -/
theorem finrank_symplecticNormal_add_finrank_inf_add_finrank (hinj : Function.Injective B)
    (hQ : finrank K Q = 1) :
    finrank K (SymplecticNormal B W) + finrank K ↥(W ⊓ W.orthogonalBilin B) + finrank K W =
      finrank K V := by
  obtain ⟨e, hnd⟩ := exists_nondegenerate_compr₂_of_injective hinj hQ
  have h := finrank_symplecticNormal_add_finrank_inf_add_finrank_eq_finrank_add_finrank_inf_ker
    (B.compr₂ e.toLinearMap) W
  dsimp only [SymplecticNormal] at h ⊢
  rwa [hnd.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero,
    Submodule.orthogonalBilin_compr₂_of_injective (B := B) e.injective W] at h

/-- **Dimension of the symplectic normal space of an isotropic subspace.** If the bilinear map
`B : V → Hom(V, Q)` is injective, `Q` is one-dimensional and `W` is isotropic, then
`dim (W^⊥ ⧸ W) + 2 dim W = dim V`. -/
theorem finrank_symplecticNormal_add_two_mul_finrank (hinj : Function.Injective B)
    (hQ : finrank K Q = 1) (hW : W ≤ W.orthogonalBilin B) :
    finrank K (SymplecticNormal B W) + 2 * finrank K W = finrank K V := by
  have := finrank_symplecticNormal_add_finrank_inf_add_finrank W hinj hQ
  rw [inf_eq_left.2 hW] at this
  omega

/-- In a finite-dimensional ambient space, if `W ≤ W^⊥` meets the kernel of a scalar-valued
bilinear form trivially, the symplectic normal space has dimension `dim V - 2 dim W`. -/
theorem finrank_symplecticNormal {B : LinearMap.BilinForm K V} (hker : W ⊓ B.ker = ⊥)
    (hW : W ≤ W.orthogonalBilin B) :
    finrank K (SymplecticNormal B W) = finrank K V - 2 * finrank K W := by
  have h := finrank_symplecticNormal_add_finrank_inf_add_finrank_eq_finrank_add_finrank_inf_ker B W
  rw [inf_eq_left.mpr hW, hker, finrank_bot, add_zero] at h
  omega

/-- **The symplectic normal space of a half-dimensional isotropic subspace is zero.** If the
bilinear map `B : V → Hom(V, Q)` is injective, `Q` is one-dimensional and `W` is isotropic,
then the symplectic normal space `W^⊥ ⧸ W` is zero exactly when
`2 dim W = dim V`. -/
theorem subsingleton_symplecticNormal_iff (hinj : Function.Injective B) (hQ : finrank K Q = 1)
    (hW : W ≤ W.orthogonalBilin B) :
    Subsingleton (SymplecticNormal B W) ↔ 2 * finrank K W = finrank K V := by
  rw [← finrank_zero_iff (R := K), ← finrank_symplecticNormal_add_two_mul_finrank hinj hQ hW]
  omega

end Field

end LinearMap
