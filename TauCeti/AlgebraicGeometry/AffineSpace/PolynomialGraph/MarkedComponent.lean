/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import TauCeti.AlgebraicGeometry.AffineSpace.Line
public import TauCeti.AlgebraicGeometry.AffineSpace.PolynomialGraph.Basic
public import TauCeti.AlgebraicGeometry.Geometrically.Opens
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint

/-!
# The marked component of a Kronecker graph pulled back along a chart

Let `k` be a field, `π : V ⟶ Spec k[X_0, …, X_{m-1}]` a morphism locally of finite type, and
`y : Spec k ⟶ V` a rational point with `π ∘ y` the origin. For a base `B ≠ 0` the graph
`a_B : Spec k[T] → Spec k[X_0, …, X_{m-1}]`, `T ↦ (T, T ^ B, …, T ^ (B ^ (m - 1)))`, of the
Kronecker substitution `MvPolynomial.polynomialGraph k m B` sends the origin to the origin, so `y`
and the origin of the line define a rational point `w = (y, 0)` of the fibre product
`W = V ×_{Spec k[X]} Spec k[T]`. The *marked component* is the connected component of `W` through
`w`. It is open and closed, because `W` is locally Noetherian, and is given its open subscheme
structure; it is affine when `V` is. Write `j` for its inclusion into `W`, and `g = pr_V ∘ j`,
`q = pr_{Spec k[T]} ∘ j`, and `c` for the lift of `w`, so that `g ∘ c = y` and `q ∘ c = 0`.

When `π` is étale (an *étale chart*), `q` is étale, so the marked component is smooth of relative
dimension one over `Spec k`, with `c` a section of its structure morphism, and it is
geometrically integral over `Spec k` (hence integral). If `π` maps the complement of `U ⊆ V` into a
hypersurface `V(h)` whose pullback `φ(h)` along `a_B` is nonzero, the principal open `D(φ(h))` of
the line pulls back into `g⁻¹(U)` (this step holds over any commutative ring), and `g⁻¹(U)` is a
nonempty dense open subset of the marked component, although `y` itself may lie outside `U`.

The construction is compatible with extending the base field: for a field `K` with
`t : Spec K ⟶ Spec k`, the preimage of the marked component in `W_K = W ×_{Spec k} Spec K` is its
base change, and is the connected component of `W_K` through the base change of the marked point,
because a connected scheme with a rational point is geometrically connected. For an étale chart
this base change is integral, and the preimage of `g⁻¹(U)` in it is nonempty and dense.

When `W` is connected, for instance when `π` is an open immersion, the marked component is all of
`W`. For the identity chart of affine space, `W` is identified with the line by its second
projection, so `q` is an isomorphism and `g = a_B ∘ q`.

Taking the component through `w`, rather than all of `W`, matters: `W` can be disconnected even
when `V` is integral. Over `𝔽_3`, the chart `π(x, z) = (x, z² - 1 - 2x)` on `Spec 𝔽_3[x, z, z⁻¹]`
pulls the graph `T ↦ (T, T²)` back to `z² = (T + 1)²`, two disjoint copies of `D(T + 1)`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.markedComponent`: the connected component of the fibre product
  through `(y, 0)`, as an open subscheme.
* `AlgebraicGeometry.Scheme.Hom.markedComponentPoint`: the lift `c` of `(y, 0)` to it.

## Main results

* `AlgebraicGeometry.Scheme.Hom.markedComponent_eq_top_iff`: the marked component is the whole
  fibre product exactly when the fibre product is connected.
* `AlgebraicGeometry.Scheme.Hom.markedComponent_eq_top`: this holds when the chart is an open
  immersion.
* `AlgebraicGeometry.Scheme.Hom.isIso_markedComponent_ι_snd`: when the chart is an isomorphism,
  such as the identity, the projection of the marked component to the line is an isomorphism.
* `AlgebraicGeometry.Scheme.Hom.smoothOfRelativeDimension_markedComponent`: for an étale chart the
  marked component is smooth of relative dimension one over `Spec k`.
* `AlgebraicGeometry.Scheme.Hom.geometricallyIntegral_markedComponent`: for an étale chart it is
  geometrically integral over `Spec k`.
* `AlgebraicGeometry.Scheme.Hom.isIntegral_markedComponent`: for an étale chart it is integral.
* `AlgebraicGeometry.Scheme.Hom.preimage_snd_basicOpen_subset_preimage_fst`: the principal open
  `D(φ(h))` pulls back into the preimage of `U`.
* `AlgebraicGeometry.Scheme.Hom.nonempty_preimage_markedComponent`: for a universally open chart,
  such as an étale one, the preimage of `U` in the marked component is nonempty.
* `AlgebraicGeometry.Scheme.Hom.dense_preimage_markedComponent`: for an étale chart and open `U`,
  this preimage is dense.
* `AlgebraicGeometry.Scheme.Hom.coe_pullback_fst_preimage_markedComponent`: the base change of
  the marked component to a field `K` is the connected component of `W_K` through the base change
  of the marked point.
* `AlgebraicGeometry.Scheme.Hom.dense_morphismRestrict_preimage_markedComponent`: for an étale
  chart, the preimage of `g⁻¹(U)` in that base change is dense.
* `AlgebraicGeometry.Scheme.Hom.exists_marked_etale_curve`: existence of a marked étale curve
  through a rational point over the origin meeting a dense open set.

## References

* M. Kisin and R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, arXiv:2103.09945v2, proofs of Corollary 5.2.7 and Proposition 5.3.5, where a curve
  through a rational point of a smooth chart meeting a dense open set is needed.
-/

public section

noncomputable section

open CategoryTheory Limits MvPolynomial

namespace AlgebraicGeometry.Scheme.Hom

universe u

section CommRing

variable {R : Type u} [CommRing R] {m : ℕ} {V : Scheme.{u}}
  (π : V ⟶ Spec (.of (MvPolynomial (Fin m) R)))

/-- If `π` maps the complement of `U` into the hypersurface `V(h)`, then the principal open
`D(φ(h))` of the affine line, `φ` the base-`B` Kronecker substitution, pulls back into the
preimage of `U` in the fibre product: a point over `D(φ(h))` lies over a point of the graph
outside `V(h)`. -/
theorem preimage_snd_basicOpen_subset_preimage_fst (B : ℕ) {h : MvPolynomial (Fin m) R}
    {U : Set V} (hU : π '' Uᶜ ⊆ PrimeSpectrum.zeroLocus {h}) :
    pullback.snd π (Spec.map (CommRingCat.ofHom (polynomialGraph R m B))) ⁻¹'
        (PrimeSpectrum.basicOpen (polynomialGraph R m B h) : Set (PrimeSpectrum (Polynomial R))) ⊆
      pullback.fst π (Spec.map (CommRingCat.ofHom (polynomialGraph R m B))) ⁻¹' U := by
  intro x hx
  by_contra hxU
  have hx' := hU ⟨_, hxU, rfl⟩
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, Spec.map_apply] at hx'
  exact (PrimeSpectrum.mem_basicOpen _ _).mp hx
    ((PrimeSpectrum.mem_zeroLocus _ _).mp hx' (Set.mem_singleton h))

end CommRing

section Field

variable {k : Type u} [Field k] {m : ℕ} {V : Scheme.{u}}
  (π : V ⟶ Spec (.of (MvPolynomial (Fin m) k))) [LocallyOfFiniteType π] {B : ℕ} (hB : B ≠ 0)
  (y : Spec (.of k) ⟶ V) (hy : y ≫ π = Spec.map (CommRingCat.ofHom constantCoeff))

/-- The point `(y, 0)` of the fibre product of `π` with the graph. -/
private def markedPullbackPoint :
    Spec (.of k) ⟶ pullback π (Spec.map (CommRingCat.ofHom (polynomialGraph k m B))) :=
  pullback.lift y (Spec.map (CommRingCat.ofHom Polynomial.constantCoeff))
    (by rw [hy, SpecMap_constantCoeff_comp_SpecMap_polynomialGraph hB])

/-- The **marked component**: for a chart `π : V ⟶ Spec k[X_0, …, X_{m-1}]`, a base `B ≠ 0` and a
rational point `y` of `V` over the origin, the connected component of the fibre product of `π` with
the graph `T ↦ (T, T ^ B, …, T ^ (B ^ (m - 1)))` through the point `(y, 0)`, with its open
subscheme structure. -/
def markedComponent :
    (pullback π (Spec.map (CommRingCat.ofHom (polynomialGraph k m B)))).Opens :=
  Scheme.connectedComponentOpen _ (markedPullbackPoint π hB y hy default)

private theorem coe_markedComponent_eq_connectedComponent :
    (π.markedComponent hB y hy : Set _) =
      connectedComponent (markedPullbackPoint π hB y hy default) :=
  Scheme.coe_connectedComponentOpen _ _

/-- The marked component is connected, and nonempty. -/
instance connectedSpace_markedComponent :
    ConnectedSpace (π.markedComponent hB y hy).toScheme :=
  inferInstanceAs (ConnectedSpace (Scheme.connectedComponentOpen _ _).toScheme)

/-- The marked component is closed as well as open in the fibre product. -/
instance isClosedImmersion_markedComponent_ι :
    IsClosedImmersion (π.markedComponent hB y hy).ι :=
  inferInstanceAs (IsClosedImmersion (Scheme.connectedComponentOpen _ _).ι)

/-- The marked component of a chart with affine source is affine, being closed in the affine fibre
product. -/
instance isAffine_markedComponent [IsAffine V] : IsAffine (π.markedComponent hB y hy).toScheme :=
  isAffine_of_isAffineHom (π.markedComponent hB y hy).ι

/-- The marked point `(y, 0)`, as a rational point of the marked component. -/
def markedComponentPoint : Spec (.of k) ⟶ (π.markedComponent hB y hy).toScheme :=
  IsOpenImmersion.lift (π.markedComponent hB y hy).ι (markedPullbackPoint π hB y hy) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, coe_markedComponent_eq_connectedComponent,
      Subsingleton.elim x default]
    exact mem_connectedComponent)

@[reassoc]
private theorem markedComponentPoint_ι :
    π.markedComponentPoint hB y hy ≫ (π.markedComponent hB y hy).ι =
      markedPullbackPoint π hB y hy :=
  IsOpenImmersion.lift_fac _ _ _

/-- The marked point lies over `y` in `V`. -/
@[reassoc (attr := simp)]
theorem markedComponentPoint_ι_fst :
    π.markedComponentPoint hB y hy ≫ (π.markedComponent hB y hy).ι ≫ pullback.fst _ _ = y := by
  rw [markedComponentPoint_ι_assoc, markedPullbackPoint, pullback.lift_fst]

/-- The marked point lies over the origin of the affine line. -/
@[reassoc (attr := simp)]
theorem markedComponentPoint_ι_snd :
    π.markedComponentPoint hB y hy ≫ (π.markedComponent hB y hy).ι ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom Polynomial.constantCoeff) := by
  rw [markedComponentPoint_ι_assoc, markedPullbackPoint, pullback.lift_snd]

/-- The marked component is the connected component of the fibre product through the image of the
marked point. -/
theorem coe_markedComponent :
    (π.markedComponent hB y hy : Set _) =
      connectedComponent
        ((π.markedComponent hB y hy).ι (π.markedComponentPoint hB y hy default)) := by
  rw [← Scheme.Hom.comp_apply, markedComponentPoint_ι, coe_markedComponent_eq_connectedComponent]

/-- The marked component is the whole fibre product exactly when the fibre product is
connected. -/
theorem markedComponent_eq_top_iff :
    π.markedComponent hB y hy = ⊤ ↔
      ConnectedSpace
        (pullback π (Spec.map (CommRingCat.ofHom (polynomialGraph k m B))) : Scheme) := by
  rw [← SetLike.coe_set_eq, coe_markedComponent_eq_connectedComponent,
    TopologicalSpace.Opens.coe_top]
  exact ⟨fun h ↦ connectedSpace_iff_univ.mpr (h ▸ isConnected_connectedComponent),
    fun _ ↦ PreconnectedSpace.connectedComponent_eq_univ _⟩

/-- For a chart that is an open immersion, such as the identity of affine space, the marked
component is the whole fibre product: the fibre product is a nonempty open subscheme of the
integral affine line, so it is integral, in particular connected. -/
@[simp]
theorem markedComponent_eq_top [IsOpenImmersion π] : π.markedComponent hB y hy = ⊤ := by
  have : Nonempty (pullback π (Spec.map (CommRingCat.ofHom (polynomialGraph k m B))) : Scheme) :=
    ⟨markedPullbackPoint π hB y hy default⟩
  have := isIntegral_of_isOpenImmersion
    (pullback.snd π (Spec.map (CommRingCat.ofHom (polynomialGraph k m B))))
  exact (π.markedComponent_eq_top_iff hB y hy).mpr inferInstance

/-- For a chart that is an isomorphism, such as the identity of affine space, the projection of
the marked component to the affine line is an isomorphism: the marked component is the whole
fibre product, which the projection identifies with the line. For the identity chart the projection
`g` to the chart is then the graph `a_B` composed with this isomorphism, by `pullback.condition`. -/
instance isIso_markedComponent_ι_snd [IsIso π] :
    IsIso ((π.markedComponent hB y hy).ι ≫ pullback.snd _ _) := by
  have : IsIso (π.markedComponent hB y hy).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ <| by
      rw [Scheme.Opens.opensRange_ι, markedComponent_eq_top]
  infer_instance

/-- The two structure morphisms of the marked component to `Spec k`, through the chart and through
the affine line, agree. -/
@[reassoc]
theorem markedComponent_ι_fst_comp_SpecMap_algebraMap :
    (π.markedComponent hB y hy).ι ≫ pullback.fst _ _ ≫ π ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin m) k))) =
      (π.markedComponent hB y hy).ι ≫ pullback.snd _ _ ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) := by
  rw [pullback.condition_assoc, SpecMap_polynomialGraph_comp_SpecMap_algebraMap]

/-- The marked point is a section of the structure morphism of the marked component to `Spec k`
through the affine line. -/
@[reassoc]
theorem markedComponentPoint_comp_SpecMap_algebraMap :
    π.markedComponentPoint hB y hy ≫ (π.markedComponent hB y hy).ι ≫ pullback.snd _ _ ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) = 𝟙 _ := by
  rw [markedComponentPoint_ι_snd_assoc, SpecMap_constantCoeff_comp_SpecMap_algebraMap]

/-- For an étale chart the marked component is smooth of relative dimension one over `Spec k`,
through its étale projection to the affine line. -/
instance smoothOfRelativeDimension_markedComponent [Etale π] :
    SmoothOfRelativeDimension 1 ((π.markedComponent hB y hy).ι ≫ pullback.snd _ _ ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) :=
  inferInstanceAs (SmoothOfRelativeDimension (0 + (0 + 1)) _)

/-- For a universally open chart, such as an étale one, and `φ(h) ≠ 0`, with `φ` the base-`B`
Kronecker substitution, the marked component meets the preimage of the principal open `D(φ(h))` of
the affine line: its projection to the line is open and nonempty, and the line is irreducible. -/
theorem nonempty_preimage_basicOpen_markedComponent [UniversallyOpen π]
    {h : MvPolynomial (Fin m) k} (hh : polynomialGraph k m B h ≠ 0) :
    (((π.markedComponent hB y hy).ι ≫ pullback.snd _ _) ⁻¹'
      (PrimeSpectrum.basicOpen (polynomialGraph k m B h) :
        Set (PrimeSpectrum (Polynomial k)))).Nonempty :=
  ((π.markedComponent hB y hy).ι ≫ pullback.snd _ _).isOpenMap.denseRange_of_isPreirreducibleSpace
    |>.exists_mem_open (PrimeSpectrum.basicOpen _).isOpen
      ⟨(⊥ : PrimeSpectrum (Polynomial k)), (PrimeSpectrum.mem_basicOpen _ _).mpr hh⟩

/-- If the universally open chart `π`, such as an étale one, maps the complement of `U` into a
hypersurface `V(h)` with `φ(h) ≠ 0`, `φ` the base-`B` Kronecker substitution, then the preimage of
`U` in the marked component is nonempty. The marked point itself need not lie in it. -/
theorem nonempty_preimage_markedComponent [UniversallyOpen π] {h : MvPolynomial (Fin m) k}
    {U : Set V} (hU : π '' Uᶜ ⊆ PrimeSpectrum.zeroLocus {h}) (hh : polynomialGraph k m B h ≠ 0) :
    (((π.markedComponent hB y hy).ι ≫ pullback.fst _ _) ⁻¹' U).Nonempty :=
  (π.nonempty_preimage_basicOpen_markedComponent hB y hy hh).mono fun _ hx ↦
    π.preimage_snd_basicOpen_subset_preimage_fst B hU hx

variable {K : Type u} [Field K] (t : Spec (.of K) ⟶ Spec (.of k))

/-- **The marked component after extending the base field.** For a field `K` with a morphism
`t : Spec K ⟶ Spec k`, the base change of the marked component, that is, its preimage in
`W_K = W ×_{Spec k} Spec K`, is the connected component of `W_K` through the base change
`(c_K, t)` of the marked point: the marked component does not split after extending the field,
even though `W_K` itself may be disconnected. For an étale chart this base change is moreover
integral, by `TauCeti.AlgebraicGeometry.isIntegral_pullback_fst_preimage`. -/
theorem coe_pullback_fst_preimage_markedComponent :
    (pullback.fst (pullback.snd π (Spec.map (CommRingCat.ofHom (polynomialGraph k m B))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) t ⁻¹ᵁ
        π.markedComponent hB y hy : Set _) =
      connectedComponent (pullback.lift
        (f := pullback.snd π (Spec.map (CommRingCat.ofHom (polynomialGraph k m B))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) (g := t)
        (t ≫ π.markedComponentPoint hB y hy ≫ (π.markedComponent hB y hy).ι) (𝟙 _)
        (by simp only [Category.assoc, markedComponentPoint_comp_SpecMap_algebraMap,
          Category.comp_id, Category.id_comp]) default) := by
  -- the marked component is connected with a rational point, hence geometrically connected, so
  -- its base change is connected; it is open and closed in `W_K`
  have := TauCeti.geometricallyConnected_of_section
    (π.markedComponentPoint_comp_SpecMap_algebraMap hB y hy)
  have hconn : ConnectedSpace (pullback.fst (pullback.snd π
      (Spec.map (CommRingCat.ofHom (polynomialGraph k m B))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) t ⁻¹ᵁ
        π.markedComponent hB y hy).toScheme := inferInstance
  refine IsPreconnected.eq_connectedComponent_of_isClopen
    (isConnected_iff_connectedSpace.mpr hconn).isPreconnected
    ⟨((π.markedComponent hB y hy).isClosedImmersion_ι_iff.mp inferInstance).preimage
      (Scheme.Hom.continuous _), TopologicalSpace.Opens.isOpen _⟩ ?_
  -- the projection of the base-changed marked point to `W` is the marked point, which lies in `C`
  rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, pullback.lift_fst,
    Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact (π.markedComponent hB y hy).range_ι.le ⟨_, rfl⟩

variable [Etale π]

/-- The marked component of an étale chart is geometrically integral over `Spec k`, being
connected, smooth over `k`, and equipped with a rational point. -/
instance geometricallyIntegral_markedComponent :
    GeometricallyIntegral ((π.markedComponent hB y hy).ι ≫ pullback.snd _ _ ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) :=
  have := SmoothOfRelativeDimension.smooth 1 ((π.markedComponent hB y hy).ι ≫ pullback.snd _ _ ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))
  TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral_of_section
    (π.markedComponentPoint_comp_SpecMap_algebraMap hB y hy)

/-- The marked component of an étale chart is integral, being geometrically integral over
`Spec k`. -/
instance isIntegral_markedComponent : IsIntegral (π.markedComponent hB y hy).toScheme :=
  GeometricallyIntegral.isIntegral_of_subsingleton ((π.markedComponent hB y hy).ι ≫
    pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))

/-- If the étale chart `π` maps the complement of an open `U` into a hypersurface
`V(h)` with `φ(h) ≠ 0`, `φ` the base-`B` Kronecker substitution, then the preimage of `U` is a
nonempty, hence dense, open subset of the irreducible marked component. -/
theorem dense_preimage_markedComponent {h : MvPolynomial (Fin m) k} {U : V.Opens}
    (hU : π '' (U : Set V)ᶜ ⊆ PrimeSpectrum.zeroLocus {h}) (hh : polynomialGraph k m B h ≠ 0) :
    Dense (((π.markedComponent hB y hy).ι ≫ pullback.fst _ _) ⁻¹' U) :=
  (U.isOpen.preimage (Scheme.Hom.continuous _)).dense
    (π.nonempty_preimage_markedComponent hB y hy hU hh)

/-- **The good open after extending the base field.** If the étale chart `π` maps the complement
of an open `U` into a hypersurface `V(h)` with `φ(h) ≠ 0`, `φ` the base-`B` Kronecker
substitution, then for every field `K` with a morphism `t : Spec K ⟶ Spec k` the preimage of `U`
in the base change of the marked component, that is, the preimage of `g⁻¹(U)` under the projection
to the marked component, is dense. Since this base change is integral, hence nonempty, the
preimage is nonempty as well. -/
theorem dense_morphismRestrict_preimage_markedComponent {h : MvPolynomial (Fin m) k}
    {U : V.Opens} (hU : π '' (U : Set V)ᶜ ⊆ PrimeSpectrum.zeroLocus {h})
    (hh : polynomialGraph k m B h ≠ 0) :
    Dense ((pullback.fst (pullback.snd π (Spec.map (CommRingCat.ofHom (polynomialGraph k m B))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) t ∣_
        π.markedComponent hB y hy) ⁻¹'
      (((π.markedComponent hB y hy).ι ≫ pullback.fst _ _) ⁻¹' U)) :=
  have : Surjective t := ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  TauCeti.AlgebraicGeometry.dense_morphismRestrict_preimage
    (U.isOpen.preimage (Scheme.Hom.continuous _))
    (π.nonempty_preimage_markedComponent hB y hy hU hh)

private theorem exists_marked_etale_curve_of_isIntegral {k : Type u} [Field k] {m : ℕ}
    {V : Scheme.{u}} [IsIntegral V] [IsAffine V]
    (π : V ⟶ Spec (.of (MvPolynomial (Fin m) k))) [Etale π]
    (y : Spec (.of k) ⟶ V)
    (hy : y ≫ π = Spec.map (CommRingCat.ofHom (MvPolynomial.constantCoeff (R := k))))
    (U : V.Opens) (hU : Dense (U : Set V)) :
    ∃ (B : ℕ) (C : Scheme.{u}) (q : C ⟶ Spec (.of (Polynomial k))) (g : C ⟶ V)
      (c : Spec (.of k) ⟶ C),
      2 ≤ B ∧ IsAffine C ∧ Etale q ∧
      g ≫ π = q ≫ Spec.map (CommRingCat.ofHom (polynomialGraph k m B)) ∧
      c ≫ g = y ∧
      c ≫ q = Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff (R := k))) ∧
      SmoothOfRelativeDimension 1
        (q ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) ∧
      GeometricallyIntegral
        (q ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) ∧
      (g ⁻¹ᵁ U : Set C).Nonempty ∧ Dense (g ⁻¹ᵁ U : Set C) := by
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨h, hh, hsub⟩ := π.exists_ne_zero_image_subset_zeroLocus U.isOpen.isClosed_compl
    (Set.compl_ne_univ.mpr hU.nonempty)
  obtain ⟨B, hB2, -, hφ⟩ := exists_avoiding_graph hh
  have hB : B ≠ 0 := by omega
  refine ⟨B, (π.markedComponent hB y hy).toScheme,
    (π.markedComponent hB y hy).ι ≫ pullback.snd _ _,
    (π.markedComponent hB y hy).ι ≫ pullback.fst _ _,
    π.markedComponentPoint hB y hy, hB2, inferInstance, inferInstance,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
  · exact π.markedComponentPoint_ι_fst hB y hy
  · exact π.markedComponentPoint_ι_snd hB y hy
  · rw [Category.assoc]
    exact inferInstance
  · rw [Category.assoc]
    exact inferInstance
  · exact π.nonempty_preimage_markedComponent hB y hy hsub hφ
  · exact π.dense_preimage_markedComponent hB y hy hsub hφ

/-- **The marked étale curve over an étale chart.** Given a scheme `V` with an étale morphism
`π : V ⟶ Spec k[X_0, …, X_{m-1}]` over a field `k`, a `k`-rational point `y` of `V` with `π(y) = 0`,
and a dense open `U ⊆ V`, there exist a base `B ≥ 2`, an affine curve `C` smooth of relative
dimension one and geometrically integral over `k`, an étale morphism `q : C ⟶ Spec k[T]`, a
morphism `g : C ⟶ V` with `π ∘ g = a_B ∘ q`, and a `k`-point `c` of `C` with `g(c) = y` and
`q(c) = 0` such that `g⁻¹(U)` is nonempty and dense in `C`. -/
theorem exists_marked_etale_curve {k : Type u} [Field k] {m : ℕ} {V : Scheme.{u}}
    (π : V ⟶ Spec (.of (MvPolynomial (Fin m) k))) [Etale π]
    (y : Spec (.of k) ⟶ V)
    (hy : y ≫ π = Spec.map (CommRingCat.ofHom (MvPolynomial.constantCoeff (R := k))))
    (U : V.Opens) (hU : Dense (U : Set V)) :
    ∃ (B : ℕ) (C : Scheme.{u}) (q : C ⟶ Spec (.of (Polynomial k))) (g : C ⟶ V)
      (c : Spec (.of k) ⟶ C),
      2 ≤ B ∧ IsAffine C ∧ Etale q ∧
      g ≫ π = q ≫ Spec.map (CommRingCat.ofHom (polynomialGraph k m B)) ∧
      c ≫ g = y ∧
      c ≫ q = Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff (R := k))) ∧
      SmoothOfRelativeDimension 1
        (q ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) ∧
      GeometricallyIntegral
        (q ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) ∧
      (g ⁻¹ᵁ U : Set C).Nonempty ∧ Dense (g ⁻¹ᵁ U : Set C) := by
  have : Smooth (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := k) (σ := Fin m)))) :=
    HasRingHomProperty.Spec_iff.mpr <| by
      rw [CommRingCat.hom_ofHom, ← MvPolynomial.algebraMap_eq, RingHom.smooth_algebraMap]
      infer_instance
  obtain ⟨V₀, hV₀, hV₀int, -, y₀, hy₀_ι⟩ :=
    Smooth.exists_isAffineOpen_isIntegral_of_mem
      (π ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := k)))) y
      (TopologicalSpace.Opens.mem_top (y default))
  have : IsAffine V₀.toScheme := hV₀
  have : IsIntegral V₀.toScheme := hV₀int
  have : Etale (V₀.ι ≫ π) := inferInstanceAs (Etale (V₀.ι ≫ π))
  have hy₀ : y₀ ≫ (V₀.ι ≫ π) = Spec.map (CommRingCat.ofHom MvPolynomial.constantCoeff) := by
    rw [← Category.assoc, hy₀_ι, hy]
  have hU₀ : Dense ((V₀.ι ⁻¹ᵁ U : V₀.toScheme.Opens) : Set V₀.toScheme) :=
    hU.preimage V₀.ι.isOpenMap
  obtain ⟨B, C, q, g₀, c, hB2, _, _, hg₀, hcg₀, hcq, hsmooth, hgi, hne, hdense⟩ :=
    exists_marked_etale_curve_of_isIntegral (V₀.ι ≫ π) y₀ hy₀ (V₀.ι ⁻¹ᵁ U) hU₀
  refine ⟨B, C, q, g₀ ≫ V₀.ι, c, hB2, inferInstance, inferInstance,
    by rw [Category.assoc, hg₀], by rw [← Category.assoc, hcg₀, hy₀_ι], hcq,
    hsmooth, hgi, ?_, ?_⟩
  · simpa only [Scheme.Hom.comp_preimage] using hne
  · simpa only [Scheme.Hom.comp_preimage] using hdense

end Field

end AlgebraicGeometry.Scheme.Hom
