/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Square
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Slice
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.PeriodicTorus

/-!
# The normal operator of an orbit torus in a symplectic suspension

Let `φ` be a diffeomorphism of a manifold `M`, `x` a periodic point of least period `d`, and let
`(ℝ / ℤ) × Y_φ` carry a block almost complex structure `J`, descended along the covering map
`q : ((s, t), y) ↦ ([s], [t, y])` from the structure `j₀ ⊕ K` of `(ℝ × ℝ) × M`
(`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`). The orbit torus of `x`, the
embedding `(s, θ) ↦ (s, γ_x θ)` of `(ℝ / ℤ) × (ℝ / dℤ)`
(`TauCeti.SmoothMappingTorus.orbitTorusEmbedding`), is pseudoholomorphic, so it has a complex
normal bundle and a normal Cauchy–Riemann operator `D_N`
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`): in Taubes's count of embedded
pseudoholomorphic curves, the operator whose kernels and twisted determinant signs decide the
regularity and the label of the torus. On the cover, the orbit torus lifts to the horizontal slice
`z ↦ (z, x)`, whose normal operator is half the vertical operator `∂s + K(t) ∂t` of the loop
`t ↦ K_((s, t), x)` (`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Slice`). This file
identifies the normal operator of the orbit torus in `(ℝ / ℤ) × Y_φ` with that of the slice.

* **The covering square.** The slice followed by `q` is the quotient map
  `π : ℝ × ℝ → (ℝ / ℤ) × (ℝ / dℤ)` followed by the orbit torus
  (`TauCeti.SmoothMappingTorus.suspensionCover_comp_prodMkLeft`). The map `q` is a
  pseudoholomorphic local diffeomorphism
  (`TauCeti.SmoothMappingTorus.isPseudoholomorphic_suspensionCover`) and `π` a pseudoholomorphic
  map whose derivative is the identity of `ℝ × ℝ`.
* **Naturality.** The normal maps `N` of the square, induced by the derivative of `q`, carry the
  normal operator of the slice at `z` to that of the orbit torus at `π z`, on sections `ν'` of the
  slice and `ν` of the torus with `N ν' = ν ∘ π`
  (`TauCeti.SmoothMappingTorus.normalMap_fiberEquiv_normalCauchyRiemannOperator_prodMkLeft`). This
  is `TauCeti.SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_eq_comp`
  for this square.
* **The vertical operator.** If moreover `ν' = [(0, v)]` near `z` for a vertical function
  `v : ℝ × ℝ → T_x M`, then `D_N ν` at `π z` sends `∂s` to half the class of the image under `q` of
  the vertical vector `∂s v + K_(z, x) ∂t v`
  (`fiberEquiv_normalCauchyRiemannOperator_orbitTorusEmbedding_apply_stdComplexLineReal`, in
  `TauCeti.SmoothMappingTorus`), and `D_N ν` vanishes at `π z` exactly when the vertical operator
  vanishes on `v` at `z` (`TauCeti.SmoothMappingTorus.`
  `normalCauchyRiemannOperator_orbitTorusEmbedding_eq_zero_iff`). Read in a frame
  `Φ(t) : W → T_x M` that is complex linear from a complex structure `J₀` of `W`, writing
  `v = Φ(t) w`, the vertical operator is the model operator `∂s + J₀ ∂t + S(t)` of the connection
  `S` of `Φ` (`TauCeti.SmoothMappingTorus.`
  `fiberEquiv_normalCauchyRiemannOperator_orbitTorusEmbedding_apply_stdComplexLineReal_of_frame`).

The sections `ν'` of the slice and their vertical parts `v` are inputs here. A normal section of
the orbit torus lifts to a section of the slice whose vertical part is invariant under the deck
transformations of the square, `v (s + 1, t) = v (s, t)` and `R v (s, t + d) = v (s, t)` for the
return map `R = dφ^d_x`; constructing that lift is not done here.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893 (the normal operators of the tori of a count).
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, Section 3 (the tori of periodic orbits in a symplectic suspension).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator and its independence of coordinates).
-/

public noncomputable section

open Bundle Set Module Filter Function
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {d : ℕ} {x : M} (hx : IsPeriodicPt φ d x) [Fact (0 < (d : ℝ))]

/-- The orbit torus `(s, t) ↦ (s, [t, x])` of a point `x` of least period `d`, as a smooth
embedding of the torus `(ℝ / ℤ) × (ℝ / dℤ)` in `(ℝ / ℤ) × Y_φ`. -/
def orbitTorusEmbedding (hmin : minimalPeriod φ x = d) :
    SmoothEmbedding (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞
      (UnitAddCircle × AddCircle (d : ℝ)) (UnitAddCircle × SmoothMappingTorus φ) where
  toContMDiffMap := ⟨orbitTorus φ hx, contMDiff_orbitTorus hx⟩
  isSmoothEmbedding_toFun := (isSmoothEmbedding_orbitTorus_iff hx (by simp)).2 hmin

/-- The orbit torus embedding is the orbit torus `(s, θ) ↦ (s, γ_x θ)`. -/
@[simp]
theorem coe_orbitTorusEmbedding (hmin : minimalPeriod φ x = d) :
    ⇑(orbitTorusEmbedding hx hmin) = orbitTorus φ hx :=
  (rfl)

/-- **The covering square of an orbit torus.** The slice `z ↦ (z, x)` of `(ℝ × ℝ) × M`, followed by
the covering map of `(ℝ / ℤ) × Y_φ`, is the quotient map `ℝ × ℝ → (ℝ / ℤ) × (ℝ / dℤ)` followed by
the orbit torus of `x`. -/
theorem suspensionCover_comp_prodMkLeft (hmin : minimalPeriod φ x = d) :
    suspensionCover φ ∘ SmoothEmbedding.prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x =
      orbitTorusEmbedding hx hmin ∘
        Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → AddCircle (d : ℝ)) := by
  funext ⟨s, t⟩
  simp [orbitTorus_apply, closedOrbit_coe]

section Block

variable (K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2))
  (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 (K p).toLinearMap.toContinuousLinearMap))
  (hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p)
  (ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
    mfderiv I I φ.symm p.2 (K p v) = K (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v))

/-- The structure `(a, b) ↦ (-b, a)` on the plane, the horizontal block of the suspension. -/
local notation "j₀" => AlmostComplexStructure.constSmooth (AlmostComplexStructure.product ℝ)

/-- The block structure `j₀ ⊕ K` on the cover `(ℝ × ℝ) × M`. -/
local notation "KC" => SmoothAlmostComplexStructure.prodFamily j₀ K hK

variable (hn : (∞ : ℕ∞ω) ≠ 0) (hmin : minimalPeriod φ x = d)

/-- The orbit torus of `x` as an embedding. -/
local notation "fT" => orbitTorusEmbedding hx hmin

/-- The slice `z ↦ (z, x)` of the cover. -/
local notation "gS" => SmoothEmbedding.prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x

/-- The descended block structure on `(ℝ / ℤ) × Y_φ`. -/
local notation "JX" => suspensionAlmostComplexStructure φ hK hs ht

/-- The quotient map `ℝ × ℝ → (ℝ / ℤ) × (ℝ / dℤ)`. -/
local notation "πT" => Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → AddCircle (d : ℝ))

/-- The tangent planes of the orbit torus are invariant under the descended block structure. -/
theorem mapsTo_tangentRange_orbitTorusEmbedding
    (p : UnitAddCircle × AddCircle (d : ℝ)) :
    MapsTo (JX (fT p)) ((fT).isImmersion.tangentRange p hn)
      ((fT).isImmersion.tangentRange p hn) :=
  SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt hn <| by
    rw [coe_orbitTorusEmbedding, ← periodicTorus_eq_orbitTorus hx]
    exact IsPseudoholomorphic.isPseudoholomorphicAt
      (isPseudoholomorphic_periodicTorus_suspensionAlmostComplexStructure hx) p

/-- The normal map of the covering square sends the class of a vertical vector `(0, u)` at `(z, x)`
to the class of its image under the covering map. -/
private theorem normalMap_normalClass_zero_prod (z : ℝ × ℝ) (u : E) :
    (gS).normalMap fT hn hn (.of_eq (suspensionCover_comp_prodMkLeft hx hmin))
        ((gS).isImmersion.normalClass z hn ((0, u) : (ℝ × ℝ) × E)) =
      (fT).isImmersion.normalClass (πT z) hn
        (mfderiv (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (suspensionCover φ) (z, x)
          ((0, u) : (ℝ × ℝ) × E)) :=
  -- `tangentSpaceCast` is the identity of the model space of the tangent spaces of `(ℝ / ℤ) × Y_φ`,
  -- and the slice sends `z` to `(z, x)`.
  (SmoothEmbedding.normalMap_normalClass (gS) fT hn hn _ _).trans
    (TauCeti.apply_eq_of_tangentSpaceCast (fun y w ↦ (fT).isImmersion.normalClass (πT z) hn
      (tangentSpaceCast (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (suspensionCover φ y) (fT (πT z))
        (mfderiv (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (suspensionCover φ) y w)))
      (SmoothEmbedding.prodMkLeft_apply x z) rfl)

/-- The normal maps of the covering square are injective: the covering map is a local
diffeomorphism and the quotient map `ℝ × ℝ → (ℝ / ℤ) × (ℝ / dℤ)` has derivative the identity. -/
private theorem injective_normalMap_prodMkLeft (z : ℝ × ℝ) :
    Function.Injective
      ((gS).normalMap fT (x := z) hn hn (.of_eq (suspensionCover_comp_prodMkLeft hx hmin))) := by
  rw [← SmoothEmbedding.normalSpaceEquiv_toContinuousLinearMap (gS) fT hn hn
    ((isLocalDiffeomorph_suspensionCover φ _).isInvertible_mfderiv (by simp))
    (by rw [AddCircle.mfderiv_prodMap_coe]; exact Function.surjective_id)]
  exact ContinuousLinearEquiv.injective _

variable [RiemannianBundle (fun y : UnitAddCircle × SmoothMappingTorus φ ↦
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) 1 (ℝ × (ℝ × E))
    (fun y : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
  [RiemannianBundle (fun y : (ℝ × ℝ) × M ↦ TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I) y)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ × ℝ).prod I) 1 ((ℝ × ℝ) × E)
    (fun y : (ℝ × ℝ) × M ↦ TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I) y)]
  {P P' G G' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ P = 2 * finrank ℂ G)] [Fact (finrank ℝ P' = 2 * finrank ℂ G')]
  (hdim : finrank ℝ P = finrank ℝ (ℝ × (ℝ × E)) - finrank ℝ (ℝ × ℝ))
  (hdim' : finrank ℝ P' = finrank ℝ ((ℝ × ℝ) × E) - finrank ℝ (ℝ × ℝ))

/-- **The normal operator of an orbit torus on the suspension cover.** Let `x` be a point of least
period `d`, `ν` a section of the complex normal bundle of its orbit torus in `(ℝ / ℤ) × Y_φ`,
differentiable at `π z`, and `ν'` a section of the complex normal bundle of the slice `z ↦ (z, x)`
of `(ℝ × ℝ) × M`, differentiable at `z`, related near `z` by the normal maps `N` of the covering
square: `N ν' = ν ∘ π`. Then `N` carries the normal Cauchy–Riemann operator of the slice at `z` on
`ν'` to the normal Cauchy–Riemann operator of the orbit torus at `π z` on `ν`. The quotient map
`π : ℝ × ℝ → (ℝ / ℤ) × (ℝ / dℤ)` has derivative the identity of `ℝ × ℝ`. -/
theorem normalMap_fiberEquiv_normalCauchyRiemannOperator_prodMkLeft {z : ℝ × ℝ}
    {ν : letI := (fT).normalSpaceFiberBundle hn hdim
      letI := (fT).normalSpaceVectorBundle hn hdim
      Π y, ((fT).normalComplexStructure hn JX hdim
        (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin)).Fiber y}
    {ν' : letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      Π y, ((gS).normalComplexStructure hn KC hdim'
        (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)).Fiber y}
    (hν : letI := (fT).normalSpaceFiberBundle hn hdim
      letI := (fT).normalSpaceVectorBundle hn hdim
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ, G))
        (fun y ↦ TotalSpace.mk' G y (ν y)) (πT z))
    (hν' : letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, G'))
        (fun y ↦ TotalSpace.mk' G' y (ν' y)) z)
    (hνν' : letI := (fT).normalSpaceFiberBundle hn hdim
      letI := (fT).normalSpaceVectorBundle hn hdim
      letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      ∀ᶠ y in 𝓝 z,
        (gS).normalMap fT hn hn (.of_eq (suspensionCover_comp_prodMkLeft hx hmin))
            (((gS).normalComplexStructure hn KC hdim'
              (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)).fiberEquiv y
                (ν' y)) =
          ((fT).normalComplexStructure hn JX hdim
            (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin)).fiberEquiv (πT y)
              (ν (πT y)))
    (w : ℝ × ℝ) :
    letI := (fT).normalSpaceFiberBundle hn hdim
    letI := (fT).normalSpaceVectorBundle hn hdim
    letI := (gS).normalSpaceFiberBundle hn hdim'
    letI := (gS).normalSpaceVectorBundle hn hdim'
    (gS).normalMap fT hn hn (.of_eq (suspensionCover_comp_prodMkLeft hx hmin))
        (((gS).normalComplexStructure hn KC hdim'
          (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)).fiberEquiv z
            ((gS).normalCauchyRiemannOperator P' hn j₀ KC hdim'
              (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x) ν' z w)) =
      ((fT).normalComplexStructure hn JX hdim
        (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin)).fiberEquiv (πT z)
          ((fT).normalCauchyRiemannOperator P hn
            (SmoothAlmostComplexStructure.addCircleProd 1 d) JX hdim
            (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin) ν (πT z) w) := by
  have hπ : IsPseudoholomorphicAt j₀ (SmoothAlmostComplexStructure.addCircleProd 1 d) πT z := by
    rw [← SmoothAlmostComplexStructure.product_eq_constSmooth]
    exact (SmoothAlmostComplexStructure.isPseudoholomorphic_prodMap_coe 1 d).isPseudoholomorphicAt z
  have h := SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_eq_comp hn hn
    (suspensionCover_comp_prodMkLeft hx hmin) (by simp) (by simp) hdim hdim'
    ((isLocalDiffeomorph_suspensionCover φ).contMDiff.of_le (by simp))
    (Eventually.of_forall fun y ↦ SmoothEmbedding.isPseudoholomorphicAt_prodMkLeft j₀ K hK x y)
    (Eventually.of_forall fun p ↦
      (isPseudoholomorphic_suspensionCover φ hK hs ht).isPseudoholomorphicAt p) hπ
    (Eventually.of_forall fun y ↦
      (isLocalDiffeomorph_suspensionCover φ _).isInvertible_mfderiv (by simp))
    (Eventually.of_forall fun y ↦ by
      rw [AddCircle.mfderiv_prodMap_coe]
      exact Function.surjective_id)
    (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin)
    (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x) hν hν' hνν' w
  rwa [AddCircle.mfderiv_prodMap_coe] at h

/-- **The normal operator of an orbit torus is half its vertical operator.** In the setting of
`TauCeti.SmoothMappingTorus.normalMap_fiberEquiv_normalCauchyRiemannOperator_prodMkLeft`, let the
lift `ν'` of `ν` to the slice be `ν' y = [(0, v y)]` near `z`, for a vertical function
`v : ℝ × ℝ → T_x M`. Then the normal Cauchy–Riemann operator of the orbit torus at `π z` sends `∂s`
to half the class of the image under the covering map of the vertical vector
`∂s v + K_(z, x) ∂t v`: the vertical operator of the loop `t ↦ K_((z.1, t), x)` applied to `v` at
`z`. -/
theorem fiberEquiv_normalCauchyRiemannOperator_orbitTorusEmbedding_apply_stdComplexLineReal
    {z : ℝ × ℝ}
    {ν : letI := (fT).normalSpaceFiberBundle hn hdim
      letI := (fT).normalSpaceVectorBundle hn hdim
      Π y, ((fT).normalComplexStructure hn JX hdim
        (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin)).Fiber y}
    {ν' : letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      Π y, ((gS).normalComplexStructure hn KC hdim'
        (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)).Fiber y}
    (hν : letI := (fT).normalSpaceFiberBundle hn hdim
      letI := (fT).normalSpaceVectorBundle hn hdim
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ, G))
        (fun y ↦ TotalSpace.mk' G y (ν y)) (πT z))
    (hν' : letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, G'))
        (fun y ↦ TotalSpace.mk' G' y (ν' y)) z)
    (hνν' : letI := (fT).normalSpaceFiberBundle hn hdim
      letI := (fT).normalSpaceVectorBundle hn hdim
      letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      ∀ᶠ y in 𝓝 z,
        (gS).normalMap fT hn hn (.of_eq (suspensionCover_comp_prodMkLeft hx hmin))
            (((gS).normalComplexStructure hn KC hdim'
              (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)).fiberEquiv y
                (ν' y)) =
          ((fT).normalComplexStructure hn JX hdim
            (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin)).fiberEquiv (πT y)
              (ν (πT y)))
    {v : ℝ × ℝ → E}
    (hv : letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      ∀ᶠ y in 𝓝 z, (gS).isImmersion.normalClass y hn ((0, v y) : (ℝ × ℝ) × E) =
        ((gS).normalComplexStructure hn KC hdim'
          (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)).fiberEquiv y (ν' y)) :
    letI := (fT).normalSpaceFiberBundle hn hdim
    letI := (fT).normalSpaceVectorBundle hn hdim
    ((fT).normalComplexStructure hn JX hdim
        (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin)).fiberEquiv (πT z)
          ((fT).normalCauchyRiemannOperator P hn
            (SmoothAlmostComplexStructure.addCircleProd 1 d) JX hdim
            (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin) ν (πT z)
            stdComplexLineReal) =
      (2⁻¹ : ℝ) • (fT).isImmersion.normalClass (πT z) hn
        (mfderiv (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (suspensionCover φ) (z, x)
          ((0, orbitTorusVerticalOperator (verticalFamilyAt K z.1 x) v z) : (ℝ × ℝ) × E)) := by
  let := (fT).normalSpaceFiberBundle hn hdim
  let := (fT).normalSpaceVectorBundle hn hdim
  let := (gS).normalSpaceFiberBundle hn hdim'
  let := (gS).normalSpaceVectorBundle hn hdim'
  rw [← normalMap_fiberEquiv_normalCauchyRiemannOperator_prodMkLeft hx K hK hs ht hn hmin hdim hdim'
    hν hν' hνν',
    SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply_stdComplexLineReal
      hn K hK hdim'
      (SmoothEmbedding.mdifferentiableAt_section_fiberEquiv (by simp) hdim'
        (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x) hν') hv,
    map_smul, normalMap_normalClass_zero_prod hx hn hmin]

open SmoothEmbedding in
/-- **The normal operator of an orbit torus in a frame.** In the setting of
`TauCeti.SmoothMappingTorus.`
`fiberEquiv_normalCauchyRiemannOperator_orbitTorusEmbedding_apply_stdComplexLineReal`, let
`Φ(t) : W → T_x M` be a path of frames, differentiable and invertible at `t = z.2`, where it
intertwines a complex structure `J₀` of `W` with `K_(z, x)`, and let the vertical part of `ν'` be
`y ↦ Φ(y.2) (w y)` near `z`, for `w` differentiable at `z`. Then the normal Cauchy–Riemann operator
of the orbit torus at `π z` sends `∂s` to half the class of the image under the covering map of
`Φ(z.2) (∂s w + J₀ ∂t w + S(z.2) w)`, where `S` is the connection of `Φ`
(`TauCeti.frameConnection`): in the frame `Φ` it is half the model operator
`∂s + J₀ ∂t + S(t)` of `TauCeti.orbitTorusOperator`. -/
theorem fiberEquiv_normalCauchyRiemannOperator_orbitTorusEmbedding_apply_stdComplexLineReal_of_frame
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {J₀ : W →L[ℝ] W}
    {Φ : ℝ → W →L[ℝ] E} {z : ℝ × ℝ}
    {ν : letI := (fT).normalSpaceFiberBundle hn hdim
      letI := (fT).normalSpaceVectorBundle hn hdim
      Π y, ((fT).normalComplexStructure hn JX hdim
        (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin)).Fiber y}
    {ν' : letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      Π y, ((gS).normalComplexStructure hn KC hdim'
        (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)).Fiber y}
    (hν : letI := (fT).normalSpaceFiberBundle hn hdim
      letI := (fT).normalSpaceVectorBundle hn hdim
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ, G))
        (fun y ↦ TotalSpace.mk' G y (ν y)) (πT z))
    (hν' : letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, G'))
        (fun y ↦ TotalSpace.mk' G' y (ν' y)) z)
    (hνν' : letI := (fT).normalSpaceFiberBundle hn hdim
      letI := (fT).normalSpaceVectorBundle hn hdim
      letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      ∀ᶠ y in 𝓝 z,
        (gS).normalMap fT hn hn (.of_eq (suspensionCover_comp_prodMkLeft hx hmin))
            (((gS).normalComplexStructure hn KC hdim'
              (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)).fiberEquiv y
                (ν' y)) =
          ((fT).normalComplexStructure hn JX hdim
            (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin)).fiberEquiv (πT y)
              (ν (πT y)))
    {w : ℝ × ℝ → W}
    (hv : letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      ∀ᶠ y in 𝓝 z, (gS).isImmersion.normalClass y hn ((0, Φ y.2 (w y)) : (ℝ × ℝ) × E) =
        ((gS).normalComplexStructure hn KC hdim'
          (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)).fiberEquiv y (ν' y))
    (hΦd : DifferentiableAt ℝ Φ z.2) (hw : DifferentiableAt ℝ w z) (hΦ : (Φ z.2).IsInvertible)
    (hKΦ : verticalFamilyAt K z.1 x z.2 ∘L Φ z.2 = Φ z.2 ∘L J₀) :
    letI := (fT).normalSpaceFiberBundle hn hdim
    letI := (fT).normalSpaceVectorBundle hn hdim
    ((fT).normalComplexStructure hn JX hdim
        (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin)).fiberEquiv (πT z)
          ((fT).normalCauchyRiemannOperator P hn
            (SmoothAlmostComplexStructure.addCircleProd 1 d) JX hdim
            (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin) ν (πT z)
            stdComplexLineReal) =
      (2⁻¹ : ℝ) • (fT).isImmersion.normalClass (πT z) hn
        (mfderiv (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (suspensionCover φ) (z, x)
          ((0, Φ z.2 (orbitTorusOperator J₀ (frameConnection J₀ Φ) w z)) : (ℝ × ℝ) × E)) := by
  let := (fT).normalSpaceFiberBundle hn hdim
  let := (fT).normalSpaceVectorBundle hn hdim
  let := (gS).normalSpaceFiberBundle hn hdim'
  let := (gS).normalSpaceVectorBundle hn hdim'
  rw [← normalMap_fiberEquiv_normalCauchyRiemannOperator_prodMkLeft hx K hK hs ht hn hmin hdim hdim'
    hν hν' hνν',
    fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply_stdComplexLineReal_of_frame
      hn K hK hdim'
      (SmoothEmbedding.mdifferentiableAt_section_fiberEquiv (by simp) hdim'
        (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x) hν') hv hΦd hw hΦ hKΦ,
    map_smul, normalMap_normalClass_zero_prod hx hn hmin]

open SmoothEmbedding in
/-- **The kernel of the normal operator of an orbit torus.** In the setting of
`TauCeti.SmoothMappingTorus.`
`fiberEquiv_normalCauchyRiemannOperator_orbitTorusEmbedding_apply_stdComplexLineReal`, the normal
Cauchy–Riemann operator of the orbit torus vanishes on `ν` at `π z` exactly when the vertical
operator of the loop `t ↦ K_((z.1, t), x)` vanishes on `v` at `z`. -/
theorem normalCauchyRiemannOperator_orbitTorusEmbedding_eq_zero_iff {z : ℝ × ℝ}
    {ν : letI := (fT).normalSpaceFiberBundle hn hdim
      letI := (fT).normalSpaceVectorBundle hn hdim
      Π y, ((fT).normalComplexStructure hn JX hdim
        (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin)).Fiber y}
    {ν' : letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      Π y, ((gS).normalComplexStructure hn KC hdim'
        (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)).Fiber y}
    (hν : letI := (fT).normalSpaceFiberBundle hn hdim
      letI := (fT).normalSpaceVectorBundle hn hdim
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ, G))
        (fun y ↦ TotalSpace.mk' G y (ν y)) (πT z))
    (hν' : letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, G'))
        (fun y ↦ TotalSpace.mk' G' y (ν' y)) z)
    (hνν' : letI := (fT).normalSpaceFiberBundle hn hdim
      letI := (fT).normalSpaceVectorBundle hn hdim
      letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      ∀ᶠ y in 𝓝 z,
        (gS).normalMap fT hn hn (.of_eq (suspensionCover_comp_prodMkLeft hx hmin))
            (((gS).normalComplexStructure hn KC hdim'
              (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)).fiberEquiv y
                (ν' y)) =
          ((fT).normalComplexStructure hn JX hdim
            (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin)).fiberEquiv (πT y)
              (ν (πT y)))
    {v : ℝ × ℝ → E}
    (hv : letI := (gS).normalSpaceFiberBundle hn hdim'
      letI := (gS).normalSpaceVectorBundle hn hdim'
      ∀ᶠ y in 𝓝 z, (gS).isImmersion.normalClass y hn ((0, v y) : (ℝ × ℝ) × E) =
        ((gS).normalComplexStructure hn KC hdim'
          (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)).fiberEquiv y (ν' y)) :
    letI := (fT).normalSpaceFiberBundle hn hdim
    letI := (fT).normalSpaceVectorBundle hn hdim
    (fT).normalCauchyRiemannOperator P hn (SmoothAlmostComplexStructure.addCircleProd 1 d) JX hdim
        (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin) ν (πT z) = 0 ↔
      orbitTorusVerticalOperator (verticalFamilyAt K z.1 x) v z = 0 := by
  let := (fT).normalSpaceFiberBundle hn hdim
  let := (fT).normalSpaceVectorBundle hn hdim
  let := (gS).normalSpaceFiberBundle hn hdim'
  let := (gS).normalSpaceVectorBundle hn hdim'
  have hnat := normalMap_fiberEquiv_normalCauchyRiemannOperator_prodMkLeft hx K hK hs ht hn hmin
    hdim hdim' hν hν' hνν'
  rw [← normalCauchyRiemannOperator_prodMkLeft_eq_zero_iff_orbitTorusVerticalOperator_eq_zero
    hn K hK hdim' (SmoothEmbedding.mdifferentiableAt_section_fiberEquiv (by simp) hdim'
      (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x) hν') hv]
  -- Both operators are read at the same tangent vector `w`, since `dπ` is the identity; the normal
  -- map of the square and the identifications `fiberEquiv` are injective.
  constructor
  · intro h0
    ext w
    have hw := hnat w
    -- `w` is a tangent vector of the plane, applied to a map on the tangent space of the torus;
    -- both are `ℝ × ℝ`, so `zero_apply` matches only up to this identification.
    erw [h0, zero_apply, map_zero] at hw
    rw [zero_apply]
    refine ((gS).normalComplexStructure hn KC hdim'
      (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)).fiberEquiv z |>.injective ?_
    exact injective_normalMap_prodMkLeft hx hn hmin z (hw.trans (map_zero _).symm)
      |>.trans (map_zero _).symm
  · intro h0
    ext w
    have hw := hnat w
    -- As above, `w` is read in the tangent space of the plane, here through `zero_apply`.
    erw [h0, zero_apply, map_zero, map_zero] at hw
    rw [zero_apply]
    exact ((fT).normalComplexStructure hn JX hdim
      (mapsTo_tangentRange_orbitTorusEmbedding hx K hK hs ht hn hmin)).fiberEquiv (πT z)
        |>.injective (hw.symm.trans (map_zero _).symm)

end Block

end TauCeti.SmoothMappingTorus
