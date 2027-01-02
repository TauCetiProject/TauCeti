/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import TauCeti.Geometry.Manifold.Orientation.Quotient

/-!
# The orientation of a mapping torus

Let `φ` be a diffeomorphism of a locally compact Hausdorff smooth manifold `M` preserving an
orientation `o` of `M` at every point, and let `Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its
smooth mapping torus. The integer translations `(t, x) ↦ (t + k, φ ^ (-k) x)` generating the
quotient preserve the product orientation of `ℝ × M`, in which the time direction `∂_t` comes first
and is followed by `o`. So this orientation descends to `Y_φ`
(`TauCeti.SmoothMappingTorus.orientation φ o hφ`); it is the orientation `dt` followed by the fibre
orientation `o`. It is characterised by the quotient map `(t, x) ↦ [t, x]` preserving orientation
at every point (`TauCeti.SmoothMappingTorus.eq_orientation_iff`).

Conversely, when `M` is preconnected, `Y_φ` is orientable only if `φ` preserves `o` at every point
(`TauCeti.SmoothMappingTorus.orientable_iff_forall_isOrientationPreservingAt`). An orientation of
`Y_φ` pulls back to the product orientation of the preconnected manifold `ℝ × M` or to its
opposite, so the quotient map preserves orientation from the product orientation to a suitable
orientation of `Y_φ`. The quotient map identifies the time-one translation `(t, x) ↦ (t + 1, x)`,
which preserves the product orientation, with `(t, x) ↦ (t, φ x)`, so `id × φ` and hence `φ`
preserve orientation. In particular, the mapping torus of an orientation-reversing diffeomorphism,
such as the open Möbius band, is not orientable
(`TauCeti.SmoothMappingTorus.not_orientable_of_isOrientationReversingAt`).

## Main definitions

* `TauCeti.SmoothMappingTorus.orientation φ o hφ`: the orientation of `Y_φ` descended from the
  product orientation of `ℝ × M`.

## Main results

* `TauCeti.SmoothMappingTorus.isOrientationPreservingAt_uncurry_mk`: the quotient map
  `ℝ × M → Y_φ` preserves orientation from the product orientation.
* `TauCeti.SmoothMappingTorus.eq_orientation_iff`: the orientation of `Y_φ` is the only one from
  which the quotient map preserves orientation everywhere.
* `TauCeti.SmoothMappingTorus.orientation_eq_orientationAt_orientation_iff`: a frame consisting of
  `∂_t` and a basis of the tangent space of the fibre is positive exactly when that basis is;
  `TauCeti.SmoothMappingTorus.exists_basis_mfderiv_mk` provides such frames.
* `TauCeti.SmoothMappingTorus.orientable_iff_forall_isOrientationPreservingAt`: for preconnected
  `M`, `Y_φ` is orientable exactly when `φ` preserves `o` at every point.
* `TauCeti.SmoothMappingTorus.not_orientable_of_isOrientationReversingAt`: for preconnected `M`,
  `Y_φ` is not orientable when `φ` reverses `o` at some point.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 15 (product orientations) and Chapter 21 (quotients by
  discrete group actions).
* Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.2 (mapping
  tori).
-/

public section

noncomputable section

open Function Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

open Cover Manifold.Orientation

section TimeBasis

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ} (c : Basis (Fin m) ℝ V)

/-- The basis of `ℝ × V` consisting of the unit vector `(1, 0)` and the vectors `(0, c i)`. -/
private def timeBasis : Basis (Fin (1 + m)) ℝ (ℝ × V) :=
  ((Basis.singleton (Fin 1) ℝ).prod c).reindex finSumFinEquiv

private theorem timeBasis_castAdd : timeBasis c (Fin.castAdd m 0) = ((1 : ℝ), (0 : V)) := by
  simp [timeBasis, Basis.reindex_apply, Basis.prod_apply]

private theorem timeBasis_natAdd (i : Fin m) : timeBasis c (Fin.natAdd 1 i) = ((0 : ℝ), c i) := by
  simp [timeBasis, Basis.reindex_apply, Basis.prod_apply]

end TimeBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  (φ : M ≃ₘ⟮I, I⟯ M) {m : ℕ} (o : Manifold.Orientation I M (Fin m))

/-- The product orientation of `ℝ × M`, read on the cover of the mapping torus. -/
private def coverOrientation : Manifold.Orientation (𝓘(ℝ).prod I) (Cover φ) (Fin (1 + m)) :=
  (Manifold.Orientation.real.prod o).pullback (contMDiff_ofProd_symm φ 1)
    ((isLocalDiffeomorph_ofProd_symm φ 1).isInvertible_mfderiv one_ne_zero)
    (by rw [Fintype.card_fin, finrank_prod, finrank_self, ← o.card_eq, Fintype.card_fin])

omit [T2Space M] [LocallyCompactSpace M] in
private theorem isOrientationPreservingAt_ofProd_symm (z : Cover φ) :
    IsOrientationPreservingAt (coverOrientation φ o) (Manifold.Orientation.real.prod o)
      (ofProd φ).symm z :=
  isOrientationPreservingAt_pullback _ _ _ _ z

omit [T2Space M] [LocallyCompactSpace M] in
private theorem isOrientationPreservingAt_ofProd (p : ℝ × M) :
    IsOrientationPreservingAt (Manifold.Orientation.real.prod o) (coverOrientation φ o)
      (ofProd φ) p := by
  have h : IsOrientationPreservingAt (coverOrientation φ o) (Manifold.Orientation.real.prod o)
      (ofProdDiffeomorph φ 1).symm (ofProdDiffeomorph φ 1 p) := by
    rw [coe_ofProdDiffeomorph_symm]
    exact isOrientationPreservingAt_ofProd_symm φ o _
  rw [← coe_ofProdDiffeomorph φ 1]
  exact h.diffeomorph_symm (e := (ofProdDiffeomorph φ 1).symm) one_ne_zero

variable {φ o} (hφ : ∀ x, IsOrientationPreservingAt o o φ x)
include hφ

omit [T2Space M] [LocallyCompactSpace M] in
/-- The integer translations `(t, x) ↦ (t + k, φ ^ (-k) x)` preserve the product orientation. -/
private theorem isOrientationPreservingAt_smul (k : Multiplicative ℤ) (z : Cover φ) :
    IsOrientationPreservingAt (coverOrientation φ o) (coverOrientation φ o) (k • ·) z := by
  have h : (k • · : Cover φ → Cover φ) =
      ofProd φ ∘ Prod.map (· + (k.toAdd : ℝ)) ⇑(φ ^ (-k.toAdd)) ∘ (ofProd φ).symm :=
    funext (smul_def φ k)
  rw [h]
  exact (isOrientationPreservingAt_ofProd φ o _).comp
    (((isOrientationPreservingAt_add_const _ _).prodMap
      (isOrientationPreservingAt_zpow hφ (by simp) _ _)).comp
      (isOrientationPreservingAt_ofProd_symm φ o z))

variable (φ o)

/-- The **orientation of the mapping torus** `Y_φ` of a diffeomorphism `φ` preserving an orientation
`o` of `M`: the orientation descended from the product orientation of `ℝ × M`, in which the time
direction `∂_t` comes first and is followed by `o`. -/
def orientation : Manifold.Orientation (𝓘(ℝ).prod I) (SmoothMappingTorus φ) (Fin (1 + m)) :=
  (coverOrientation φ o).quotient (isOrientationPreservingAt_smul hφ)

/-- The quotient map `(t, x) ↦ [t, x]` preserves orientation from the product orientation of
`ℝ × M` to the orientation of the mapping torus. -/
@[simp]
theorem isOrientationPreservingAt_uncurry_mk (p : ℝ × M) :
    IsOrientationPreservingAt (Manifold.Orientation.real.prod o) (orientation φ o hφ)
      (uncurry (mk φ)) p := by
  -- By definition, `(t, x) ↦ [t, x]` is the orbit projection after the identification `ofProd φ`.
  have h : uncurry (mk φ) = Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) (Cover φ)) ∘
      ofProd φ := funext fun p ↦ mk_def φ p.1 p.2
  rw [h]
  exact (isOrientationPreservingAt_quotientMk _ _ _).comp (isOrientationPreservingAt_ofProd φ o p)

/-- The orientation of the mapping torus is the only orientation from which the quotient map
`(t, x) ↦ [t, x]` preserves orientation at every point. -/
theorem eq_orientation_iff {o' : Manifold.Orientation (𝓘(ℝ).prod I) (SmoothMappingTorus φ)
    (Fin (1 + m))} :
    o' = orientation φ o hφ ↔
      ∀ p, IsOrientationPreservingAt (Manifold.Orientation.real.prod o) o' (uncurry (mk φ)) p := by
  refine ⟨fun h ↦ h ▸ isOrientationPreservingAt_uncurry_mk φ o hφ, fun h ↦ ext fun y ↦ ?_⟩
  obtain ⟨p, rfl⟩ := uncurry_mk_surjective φ y
  exact (h p).orientationAt_eq (isOrientationPreservingAt_uncurry_mk φ o hφ p)

/-- **Positive frames of a mapping torus.** Let `b` be a basis of the tangent space of the mapping
torus at `[t, x]` consisting of the time direction `∂_t` followed by the images of a basis `c` of
`T_x M` under the differential of the fibre inclusion `x ↦ [t, x]`. Then `b` is positive for the
orientation of the mapping torus exactly when `c` is positive for `o`. -/
theorem orientation_eq_orientationAt_orientation_iff {t : ℝ} {x : M}
    (c : Basis (Fin m) ℝ (TangentSpace I x))
    (b : Basis (Fin (1 + m)) ℝ (TangentSpace (𝓘(ℝ).prod I) (mk φ t x)))
    (hb₀ : b (Fin.castAdd m 0) = mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((1 : ℝ), 0)))
    (hb₁ : ∀ i, b (Fin.natAdd 1 i) = mfderiv I (𝓘(ℝ).prod I) (mk φ t) x (c i)) :
    b.orientation = (orientation φ o hφ).orientationAt (mk φ t x) ↔
      c.orientation = o.orientationAt x := by
  let B := timeBasis c
  -- The differential of `(t, x) ↦ [t, x]` carries the product basis `B` to `b`.
  have hB (i) : mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x) (B i) = b i := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Subsingleton.elim j 0, hb₀, Manifold.tangentSpaceProdEquiv_symm_apply]
      exact congrArg _ (timeBasis_castAdd c)
    · rw [hb₁, mfderiv_mk_apply φ (by simp), Manifold.tangentSpaceProdEquiv_symm_apply]
      exact congrArg _ (timeBasis_natAdd c j)
  refine ((isOrientationPreservingAt_iff_of_basis (f := uncurry (mk φ)) (x := (t, x)) B b hB).1
    (isOrientationPreservingAt_uncurry_mk φ o hφ (t, x))).symm.trans ?_
  exact (orientation_eq_orientationAt_prod_iff (x := (t, x)) _ o
    (Basis.singleton (Fin 1) ℝ) c).trans (iff_true_left (orientationAt_real t).symm)

omit hφ

omit [FiniteDimensional ℝ E] in
/-- A basis `c` of `T_x M` extends to a basis of the tangent space of the mapping torus at `[t, x]`:
the time direction `∂_t` followed by the images of `c` under the differential of the fibre inclusion
`x ↦ [t, x]`. -/
theorem exists_basis_mfderiv_mk (t : ℝ) {x : M} (c : Basis (Fin m) ℝ (TangentSpace I x)) :
    ∃ b : Basis (Fin (1 + m)) ℝ (TangentSpace (𝓘(ℝ).prod I) (mk φ t x)),
      b (Fin.castAdd m 0) = mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((1 : ℝ), 0)) ∧
        ∀ i, b (Fin.natAdd 1 i) = mfderiv I (𝓘(ℝ).prod I) (mk φ t) x (c i) := by
  obtain ⟨D, hD⟩ := (isLocalDiffeomorph_uncurry_mk φ).isInvertible_mfderiv (by simp) (t, x)
  let L : (ℝ × TangentSpace I x) ≃ₗ[ℝ] TangentSpace (𝓘(ℝ).prod I) (mk φ t x) :=
    (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)).symm.toLinearEquiv.trans
      D.toLinearEquiv
  refine ⟨(timeBasis c).map L, ?_, fun i ↦ ?_⟩
  · rw [← hD]
    exact ((timeBasis c).map_apply L _).trans (congrArg L (timeBasis_castAdd c))
  · rw [mfderiv_mk_apply φ (by simp), ← hD]
    exact ((timeBasis c).map_apply L _).trans (congrArg L (timeBasis_natAdd c i))

/-! ### Orientability -/

section Orientable

variable [PreconnectedSpace M]

omit [T2Space M] [LocallyCompactSpace M] [IsManifold I ∞ M] [PreconnectedSpace M] in
include o in
/-- The model space `ℝ × E` of the mapping torus of a manifold oriented over `Fin m` has dimension
`1 + m`. -/
theorem finrank_prod_eq : finrank ℝ (ℝ × E) = 1 + m := by
  rw [finrank_prod, finrank_self, ← o.card_eq, Fintype.card_fin]

/-- If the mapping torus of `φ` carries some orientation, the quotient map `(t, x) ↦ [t, x]`
preserves orientation everywhere from the product orientation of `ℝ × M` to some orientation of
the mapping torus. Since `ℝ × M` is preconnected, the quotient map preserves orientations everywhere
into the given orientation or into its opposite. -/
private theorem exists_forall_isOrientationPreservingAt_uncurry_mk
    (O : Manifold.Orientation (𝓘(ℝ).prod I) (SmoothMappingTorus φ) (Fin (1 + m))) :
    ∃ O' : Manifold.Orientation (𝓘(ℝ).prod I) (SmoothMappingTorus φ) (Fin (1 + m)),
      ∀ p, IsOrientationPreservingAt (Manifold.Orientation.real.prod o) O' (uncurry (mk φ)) p := by
  have hq := isLocalDiffeomorph_uncurry_mk (n := ∞) φ
  obtain h | h := forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt
    (hq.contMDiff.of_le (by simp)) (hq.isInvertible_mfderiv (by simp))
    (Manifold.Orientation.real.prod o) O
  · exact ⟨O, h⟩
  · exact ⟨-O, by simpa using h⟩

/-- If the mapping torus of a diffeomorphism `φ` of a preconnected manifold carries an orientation,
then `φ` preserves every orientation `o` of `M` at every point. The time-one translation of
`ℝ × M` preserves its product orientation and agrees with `id × φ` after the quotient map, which
preserves orientation from the product orientation for a suitable orientation of the torus. -/
private theorem isOrientationPreservingAt_of_orientation
    (O : Manifold.Orientation (𝓘(ℝ).prod I) (SmoothMappingTorus φ) (Fin (1 + m))) (x : M) :
    IsOrientationPreservingAt o o φ x := by
  let R := Manifold.Orientation.real.prod o
  obtain ⟨O', hO'⟩ := exists_forall_isOrientationPreservingAt_uncurry_mk φ o O
  have hT : IsOrientationPreservingAt R R (Prod.map (· + 1) id) ((0 : ℝ), x) :=
    (isOrientationPreservingAt_add_const 1 0).prodMap (isOrientationPreservingAt_id o x)
  have hTF : uncurry (mk φ) ∘ Prod.map (· + 1) id = uncurry (mk φ) ∘ Prod.map id φ :=
    funext fun p ↦ mk_add_one φ p.1 p.2
  have hF : IsOrientationPreservingAt R R (Prod.map id φ) ((0 : ℝ), x) :=
    (hO' _).of_comp (hTF ▸ (hO' _).comp hT)
      (mdifferentiableAt_id.prodMap (φ.mdifferentiable (by simp) x))
  refine ((φ.isLocalDiffeomorph x).isOrientationPreservingAt_or_isOrientationReversingAt
    (by simp) o o).resolve_right fun h ↦ ?_
  have hneg : IsOrientationPreservingAt R (-R) (Prod.map id φ) ((0 : ℝ), x) := by
    rw [← prod_neg_right]
    exact (isOrientationPreservingAt_id _ _).prodMap
      ((isOrientationPreservingAt_neg_right o o φ x).mpr h)
  exact not_isOrientationPreservingAt_and_isOrientationReversingAt R R _ _
    ⟨hF, (isOrientationPreservingAt_neg_right _ _ _ _).mp hneg⟩

/-- **Orientability of a mapping torus.** For a diffeomorphism `φ` of a preconnected manifold
with an orientation `o`, the mapping torus of `φ` is orientable exactly when `φ` preserves `o` at
every point. -/
theorem orientable_iff_forall_isOrientationPreservingAt :
    Orientable (𝓘(ℝ).prod I) (SmoothMappingTorus φ) ↔ ∀ x, IsOrientationPreservingAt o o φ x := by
  refine ⟨fun ⟨⟨O⟩⟩ ↦ isOrientationPreservingAt_of_orientation φ o
    (O.reindex (finCongr (finrank_prod_eq o))), fun hφ ↦ ⟨⟨?_⟩⟩⟩
  exact (orientation φ o hφ).reindex (finCongr (finrank_prod_eq o).symm)

/-- The mapping torus of a diffeomorphism of a preconnected oriented manifold which reverses the
orientation at some point is not orientable. -/
theorem not_orientable_of_isOrientationReversingAt {x : M}
    (h : IsOrientationReversingAt o o φ x) :
    ¬ Orientable (𝓘(ℝ).prod I) (SmoothMappingTorus φ) := fun hY ↦
  not_isOrientationPreservingAt_and_isOrientationReversingAt o o φ x
    ⟨(orientable_iff_forall_isOrientationPreservingAt φ o).mp hY x, h⟩

end Orientable

end SmoothMappingTorus

end TauCeti
