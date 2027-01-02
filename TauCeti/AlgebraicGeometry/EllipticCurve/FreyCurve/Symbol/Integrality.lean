/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Symbol.Certificate
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.MarkedModel.IntegralCertificate
public import TauCeti.AlgebraicGeometry.MarkedModel.RationalTameKernel
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.MilnorK
import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Symbol.TameSymbol
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth.Basic
import TauCeti.AlgebraicGeometry.Geometrically.Connected

/-!
# Integrality of `{v, w} + {-1, h}` on `y² = x (x + 1) (x + u²)`

Let `E_u` be the elliptic curve `y² = x (x + 1) (x + u²)` over the fraction field `F` of a Dedekind
domain `O`, and let `α = {v, w} + {-1, h}` be the symbol candidate of
`TauCeti.FreySymbol.candidate`, carried to the function field of the projective model. It has a
certificate over `F`: its tame values at all places of the function field are one. Whether it is
integral, that is, whether its class lies in the tame kernel of a regular proper model `M` of `E_u`
over `O`, depends on the closed fibres, and up to a factor two only on `4 u`:

* if `4 u ∈ O`, then `2 α` is integral;
* if `4 u ∉ O`, and the unit groups of the residue fields of `O` are torsion, then `m α` is integral
  for no integer `m ≠ 0`.

This holds for every regular proper model `M`; the existence of one is not claimed here. For `O = ℤ`
the first case occurs for `u = 4`. The second occurs for `u = 1 / 3`, on the curve
`y² = x (x + 1) (x + 1 / 9)`, where no nonzero multiple of `α` is integral although `α` has a
certificate over `ℚ`.

The first statement follows from the computation in the local rings of `M`, which is
`TauCeti.FreySymbol.two_nsmul_tameHom_degreeMap_toK2_candidate_eq_zero`. For the second,
`TauCeti.FreySymbol.exists_not_isOfFinAddOrder_tameHom_toK2_candidate` gives a discrete valuation
ring over `O` at which the tame symbol of `α` has infinite order. If a nonzero multiple of `α`
were integral, the tame symbols of `α` on `M` would have finite order, and then so would that at
every discrete valuation ring of the function field which contains `O`.

## Main definitions

* `TauCeti.FreySymbol.projCandidate u`: the candidate on the function field of the projective model.
* `TauCeti.FreySymbol.projCertificate u`: its certificate over `F`.

## Main results

* `TauCeti.FreySymbol.two_nsmul_toK2_projCandidate_mem_tameKernel`: `2 α` is integral if `4 u ∈ O`.
* `TauCeti.FreySymbol.toK2_projCandidate_mem_divisionHull_tameKernel_iff`: some nonzero multiple of
  `α` is integral if and only if `4 u ∈ O`.
* `TauCeti.FreySymbol.nonempty_integralCertificate_two_nsmul_projCandidate` and
  `TauCeti.FreySymbol.isEmpty_integralCertificate_zsmul_projCandidate`: the same for integral
  certificates.
* `TauCeti.FreySymbol.nonempty_integralCertificate_two_nsmul_projCandidate_four` and
  `TauCeti.FreySymbol.isEmpty_integralCertificate_zsmul_projCandidate_one_third`: the cases `u = 4`
  and `u = 1 / 3` over `ℤ`.

## References

* N. Dummigan, V. Golyshev, R. de Jeu and M. Kerr, *The 2-part of the Bloch–Kato conjecture,
  and indivisibility results, for K₂ of some elliptic curves*, arXiv:2605.11100v1,
  Proposition 10.2(2) and its proof, pp. 29–31.
-/

public section

open AlgebraicGeometry IsDedekindDomain TauCeti.AlgebraicGeometry TauCeti.SymbolCandidate
open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.FreySymbol

universe v

-- The function field of a scheme over `F` carries the `F`-algebra structure defined by its
-- structure morphism, as in the definition of integral certificates.
attribute [local instance high] Scheme.functionFieldBaseAlgebra

variable {F : Type v} [Field F] (u : F)

/-- The candidate `{v, w} + {-1, h}` on `y² = x (x + 1) (x + u²)`, as a symbol candidate on the
function field of the projective model. -/
noncomputable def projCandidate : SymbolCandidate (curve u).projModel.functionField :=
  .map ((curve u).projModelFunctionFieldBaseAlgEquiv.symm : _ →* _) (candidate u)

/-- The candidate on the projective model is `{v, w} + {-1, h}`, for the functions corresponding to
`v`, `w` and `h`. -/
theorem projCandidate_eq :
    let e := (curve u).projModelFunctionFieldBaseAlgEquiv.symm
    projCandidate u =
      .single (Units.map (e : _ →* _) (freyV u), Units.map (e : _ →* _) (freyW u)) 1 +
        .single (-1, Units.map (e : _ →* _) (freyH u)) 1 := by
  simp [projCandidate, candidate_def]

/-- The class of the candidate on the projective model corresponds to that of the candidate on the
affine equation. -/
@[simp]
theorem degreeMap_toK2_projCandidate :
    MilnorK.degreeMap ((curve u).projModelFunctionFieldEquiv : _ →+* _) 2 (toK2 (projCandidate u)) =
      toK2 (candidate u) := by
  rw [projCandidate, ← toK2_map, SymbolCandidate.map_map]
  conv_rhs => rw [← SymbolCandidate.map_id (candidate u)]
  congr 3
  ext z
  simp

/-- The certificate of `{v, w} + {-1, h}` on the function field of the projective model. -/
noncomputable def projCertificate [(curve u).IsElliptic] : SymbolCertificate F (projCandidate u) :=
  (certificate u).map (curve u).projModelFunctionFieldBaseAlgEquiv.symm

/-- The support of the certificate on the projective model consists of the places corresponding to
those in the support of `TauCeti.FreySymbol.certificate`. -/
@[simp]
theorem projCertificate_support [(curve u).IsElliptic] :
    (projCertificate u).support = (certificate u).support.map
      (Place.mapEquiv (curve u).projModelFunctionFieldBaseAlgEquiv.symm).toEmbedding :=
  SymbolCertificate.map_support _ _

variable {u} {O : Type v} [CommRing O] [Algebra O F] [IsFractionRing O F]
  (M : RegularProperModel O F (curve u).projModel ((curve u).projModel ↘ Spec (.of F)))

/-- **`2 α` is integral when `4 u` is**: if `4 u ∈ O`, then twice the class of `{v, w} + {-1, h}`
lies in the tame kernel of every regular proper model of `y² = x (x + 1) (x + u²)` over `O`. -/
theorem two_nsmul_toK2_projCandidate_mem_tameKernel [(curve u).IsElliptic]
    (h : IsLocalization.IsInteger O (4 * u)) : 2 • toK2 (projCandidate u) ∈ M.tameKernel := by
  refine RegularProperModel.mem_tameKernel_of_mem_tameKernel_functionField_of_forall_tameHom_eq_zero
    (nsmul_mem (projCertificate u).toK2_mem_tameKernel 2) fun p y _ ↦ ?_
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk y
  obtain ⟨a, ha⟩ := h
  let φ : (curve u).FunctionField →+* M.X.functionField :=
    (M.functionFieldEquiv : _ →+* M.X.functionField).comp
      ((curve u).projModelFunctionFieldEquiv.symm :
        (curve u).FunctionField →+* (curve u).projModel.functionField)
  have hφ : MilnorK.degreeMap (M.functionFieldEquiv : _ →+* M.X.functionField) 2
      (toK2 (projCandidate u)) = MilnorK.degreeMap φ 2 (toK2 (candidate u)) := by
    rw [← MilnorK.degreeMap_degreeMap, ← degreeMap_toK2_projCandidate,
      MilnorK.degreeMap_degreeMap_of_comp_eq_id (RingEquiv.symm_comp _)]
  rw [map_nsmul, M.tameHom_apply, hφ, Scheme.tameHom_def]
  refine two_nsmul_tameHom_degreeMap_toK2_candidate_eq_zero φ _ ?_
  have h4 := projModelFunctionFieldEquiv_algebraMap (curve u) (4 * u)
  rw [RingEquiv.refl_apply, ← RingEquiv.eq_symm_apply] at h4
  have := RegularProperModel.functionFieldEquiv_algebraMap_algebraMap_mem_range (M := M) y a
  rw [ha, h4] at this
  simpa only [φ, RingHom.comp_apply, RingHom.coe_coe] using this

variable [IsDedekindDomain O]

/-- **Some nonzero multiple of `α` is integral exactly when `4 u` is.** Let `O` be a Dedekind domain
whose residue fields have torsion unit groups, and `M` a regular proper model of
`y² = x (x + 1) (x + u²)` over `O`. Then a nonzero multiple of the class of `{v, w} + {-1, h}` lies
in the tame kernel of `M` if and only if `4 u ∈ O`. -/
theorem toK2_projCandidate_mem_divisionHull_tameKernel_iff [(curve u).IsElliptic]
    (hO : ∀ p : HeightOneSpectrum O, IsMulTorsion (O ⧸ p.asIdeal)ˣ) :
    toK2 (projCandidate u) ∈ M.tameKernel.divisionHull ↔ IsLocalization.IsInteger O (4 * u) := by
  refine ⟨fun h ↦ ?_, fun h ↦ AddSubgroup.mem_divisionHull.2
    ⟨2, two_ne_zero, mod_cast two_nsmul_toK2_projCandidate_mem_tameKernel M h⟩⟩
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one F _ fun p ↦ le_of_not_gt fun hp ↦ ?_
  -- a discrete valuation ring over `p` at which the tame symbol has infinite order
  obtain ⟨V, hV, hVp, hV'⟩ := exists_not_isOfFinAddOrder_tameHom_toK2_candidate hp
  refine hV' ?_
  rw [← degreeMap_toK2_projCandidate]
  refine M.isOfFinAddOrder_tameHom_of_forall_mem_range hO (curve u).topologicalKrullDim_projModel.le
    (RegularProperModel.mem_divisionHull_tameKernel_iff.1 h) _ fun a ↦ ?_
  rw [projModelFunctionFieldEquiv_algebraMap, RingEquiv.refl_apply]
  have ha : algebraMap F _ (algebraMap O F a) ∈ V := by
    rw [← ValuationSubring.mem_comap, hVp, Valuation.mem_valuationSubring_iff]
    exact p.valuation_le_one a
  exact ⟨⟨_, ha⟩, ValuationSubring.algebraMap_apply _ _⟩

/-- If `4 u ∈ O`, then `2 α` has an integral certificate relative to every regular proper model of
`y² = x (x + 1) (x + u²)` over `O`. -/
theorem nonempty_integralCertificate_two_nsmul_projCandidate [(curve u).IsElliptic]
    (h : IsLocalization.IsInteger O (4 * u)) :
    Nonempty (IntegralCertificate M (2 • projCandidate u)) := by
  have := SmoothOfRelativeDimension.smooth 1 ((curve u).projModel ↘ Spec (.of F))
  have := geometricallyConnected_of_section (curve u).projModelZero_over
  rw [IntegralCertificate.nonempty_iff (curve u).topologicalKrullDim_projModel, map_nsmul]
  exact two_nsmul_toK2_projCandidate_mem_tameKernel M h

/-- If `4 u ∉ O`, and the residue fields of `O` have torsion unit groups, then no nonzero multiple
of `α` has an integral certificate, relative to any regular proper model of
`y² = x (x + 1) (x + u²)` over `O`. -/
theorem isEmpty_integralCertificate_zsmul_projCandidate [(curve u).IsElliptic]
    (hO : ∀ p : HeightOneSpectrum O, IsMulTorsion (O ⧸ p.asIdeal)ˣ)
    (h : ¬ IsLocalization.IsInteger O (4 * u)) {m : ℤ} (hm : m ≠ 0) :
    IsEmpty (IntegralCertificate M (m • projCandidate u)) where
  false c := h <| (toK2_projCandidate_mem_divisionHull_tameKernel_iff M hO).1 <|
    AddSubgroup.mem_divisionHull.2 ⟨m, hm, by simpa using c.toK2_mem_tameKernel⟩

/-! ### The curves over `ℚ` with `u = 4` and `u = 1 / 3` -/

/-- **The case `u = 4`**: on `y² = x (x + 1) (x + 16)` the candidate `2 α` has an integral
certificate relative to every regular proper model over `ℤ`. -/
theorem nonempty_integralCertificate_two_nsmul_projCandidate_four
    (M : RegularProperModel ℤ ℚ (curve (4 : ℚ)).projModel
      ((curve (4 : ℚ)).projModel ↘ Spec (.of ℚ))) :
    Nonempty (IntegralCertificate M (2 • projCandidate (4 : ℚ))) :=
  nonempty_integralCertificate_two_nsmul_projCandidate M ⟨16, by norm_num⟩

/-- **The case `u = 1 / 3`**: on `y² = x (x + 1) (x + 1 / 9)` the candidate `α` has a certificate
over `ℚ`, `TauCeti.FreySymbol.projCertificate`, but no nonzero multiple of it has an integral
certificate, relative to any regular proper model over `ℤ`. -/
theorem isEmpty_integralCertificate_zsmul_projCandidate_one_third
    (M : RegularProperModel ℤ ℚ (curve (1 / 3 : ℚ)).projModel
      ((curve (1 / 3 : ℚ)).projModel ↘ Spec (.of ℚ))) {m : ℤ} (hm : m ≠ 0) :
    IsEmpty (IntegralCertificate M (m • projCandidate (1 / 3 : ℚ))) := by
  refine isEmpty_integralCertificate_zsmul_projCandidate M (fun p ↦ ?_) ?_ hm
  · have : Finite (ℤ ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
    exact isMulTorsion_of_finite
  · rintro ⟨a, ha⟩
    have h : (3 * a : ℚ) = 4 := by rw [← eq_intCast (algebraMap ℤ ℚ), ha]; norm_num
    norm_cast at h
    omega

end TauCeti.FreySymbol
