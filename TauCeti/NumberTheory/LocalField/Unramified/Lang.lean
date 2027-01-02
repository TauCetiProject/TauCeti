/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.AlgHom
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.Algebra.AlgebraicGroup.Borel.Descent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Conjugation
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Points
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.CompleteLocalRing
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField

/-!
# Lang's theorem over the completed maximal unramified extension

Let `E` be a nonarchimedean local field and let `σ` be the arithmetic Frobenius of the completion
`Breve E` of its maximal unramified extension. This file shows that the Lang map `x ↦ x⁻¹ σ(x)` is
surjective on the `𝒪[Breve E]`-points of a smooth affine group with connected special fibre.

The application is to Borel subgroups. Let `𝒢` be a smooth affine group over a subring of `𝒪[E]`,
with connected special fibre and with generic fibre `G`. Suppose that `G` has a Borel subgroup `B`
over an extension which embeds in `Breve E`, and that the Frobenius carries `B` to its conjugate by
an integral point `c` of `G`. Lang's theorem gives a point `h` with `σ(h) c = h`. Then `h B h⁻¹` is
fixed by the Frobenius, so that it descends to `E`, and `G` is quasi-split over `E`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.exists_inv_mul_mapValue_integerFrobenius_eq`: Lang's theorem for
  the integral points of a smooth group over `𝒪[Breve E]`.
* `TauCeti.MaxUnramifiedCompletion.exists_mapValue_frobenius_mul_eq`: a point `c ∈ G(Breve E)` of
  the generic fibre `G` of a smooth model which is integral on generators is `σ(h)⁻¹ h` for some
  `h ∈ G(Breve E)`.
* `TauCeti.MaxUnramifiedCompletion.exists_isBorel_of_mapScalarsHopfIdeal_eq_conjugate`: a criterion
  for the generic fibre of a smooth model to have a Borel subgroup over `E`.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555-563.
* V. Platonov, A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), Chapter 6.
-/

public section

open CategoryTheory TensorProduct ValuativeRel WithConv

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {R : Type u} [CommRing R]

/-- **Lang's theorem for the integral points of a smooth group over `𝒪[Breve E]`.** Let
`𝒢 = Spec H` be a formally smooth affine group over a ring `R` with a map to `𝒪[E]`, whose fibre
over the residue field of `E` is geometrically connected. Then every `y ∈ 𝒢(𝒪[Breve E])` is of the
form `x⁻¹ σ(x)`, for the arithmetic Frobenius `σ`. -/
theorem exists_inv_mul_mapValue_integerFrobenius_eq [Algebra R 𝒪[E]] [Algebra R 𝒪[Breve E]]
    [IsScalarTower R 𝒪[E] 𝒪[Breve E]] (H : _root_.CommHopfAlgCat.{u} R) [Algebra.FormallySmooth R H]
    (hH : geometricallyConnectedCommHopfAlgProperty 𝓀[E]
      (CommHopfAlgCat.baseChange (K := 𝓀[E]) H)) (y : WithConv (H →ₐ[R] 𝒪[Breve E])) :
    ∃ x : WithConv (H →ₐ[R] 𝒪[Breve E]),
      x⁻¹ * AlgHom.mapValue ((integerFrobenius E).toAlgHom.restrictScalars R) x = y := by
  exact HopfAlgebra.exists_inv_mul_mapValue_eq (k := 𝓀[E])
    (φ := (integerFrobenius E).toAlgHom.restrictScalars R) H hH (IsNoetherian.noetherian _)
    (fun x ↦ by simp) y

/-- **Lang's theorem in the generic fibre of a smooth model.** Let `K → E` be a homomorphism of
fields which restricts to a map `R → 𝒪[E]`, and let `𝒢` be a formally smooth affine group over `R`
with base change `G = Spec H` to `K`, whose fibre over the residue field of `E` is geometrically
connected. If `c ∈ G(Breve E)` is integral on generators of the coordinate ring of `𝒢`, then
`c = σ(h)⁻¹ h` for some `h ∈ G(Breve E)`, where `σ` is the arithmetic Frobenius. -/
theorem exists_mapValue_frobenius_mul_eq {K : Type u} [Field K] [Algebra R K] [Algebra K E]
    [Algebra R 𝒪[E]] (hR : ∀ r, algebraMap K E (algebraMap R K r) = algebraMap R 𝒪[E] r)
    (𝒢 : _root_.CommHopfAlgCat.{u} R) [Algebra.FormallySmooth R 𝒢]
    (h𝒢 : geometricallyConnectedCommHopfAlgProperty 𝓀[E]
      (CommHopfAlgCat.baseChange (K := 𝓀[E]) 𝒢))
    {H : Type u} [CommRing H] [HopfAlgebra K H] (e : K ⊗[R] 𝒢 ≃ₐc[K] H)
    {s : Set 𝒢} (hs : Algebra.adjoin R s = ⊤) {c : WithConv (H →ₐ[K] Breve E)}
    (hc : ∀ a ∈ s, c.ofConv (e (1 ⊗ₜ[R] a)) ∈ 𝒪[Breve E]) :
    ∃ h : WithConv (H →ₐ[K] Breve E),
      AlgHom.mapValue ((frobenius E : Breve E →ₐ[E] Breve E).restrictScalars K) h * c = h := by
  let _ : Algebra R 𝒪[Breve E] := ((algebraMap 𝒪[E] 𝒪[Breve E]).comp (algebraMap R 𝒪[E])).toAlgebra
  -- the structure map of `𝒪[Breve E]` over `R` is the composite by definition
  have : IsScalarTower R 𝒪[E] 𝒪[Breve E] := .of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra R (Breve E) := ((algebraMap K (Breve E)).comp (algebraMap R K)).toAlgebra
  -- `algebraMap R (Breve E) r` is the image of `algebraMap R K r` by definition. The action of `K`
  -- on `Breve E` is that on the completion, so `IsScalarTower.of_algebraMap_eq` does not apply.
  have : IsScalarTower R K (Breve E) := .of_algebraMap_smul fun r x ↦
    (Algebra.smul_def (algebraMap R K r) x).trans (Algebra.smul_def r x).symm
  have hcoe (r : R) : (algebraMap R 𝒪[Breve E] r : Breve E) = algebraMap R (Breve E) r := by
    rw [IsScalarTower.algebraMap_apply R 𝒪[E] 𝒪[Breve E], Valuation.HasExtension.val_algebraMap,
      ← hR, ← IsScalarTower.algebraMap_apply K E (Breve E), ← IsScalarTower.algebraMap_apply R K]
  -- the inclusion: `ι b` is the underlying element of `b` by definition
  let ι : 𝒪[Breve E] →ₐ[R] Breve E := { 𝒪[Breve E].subtype with commutes' := hcoe }
  -- the points of `G` and of `𝒢` with values in `Breve E` are the same
  let r := e.restrictPointsMulEquiv (Breve E)
  -- integrality on the generators gives integrality on `𝒢`, so `c` comes from `y ∈ 𝒢(𝒪[Breve E])`
  have hcι := (IntegralModel.mem_mrange_pointsMap_iff_of_adjoin_eq_top e ι.range hs).mpr
    fun a ha ↦ ⟨⟨_, hc a ha⟩, rfl⟩
  obtain ⟨y, hy⟩ := (AlgHom.mem_mrange_mapValue_iff (φ := ι) (f := r c)
    Subtype.val_injective).mpr fun a ↦ by
      rw [e.restrictPointsMulEquiv_apply]
      exact (IntegralModel.mem_mrange_pointsMap_iff e ι.range).mp hcι a
  obtain ⟨x, hx⟩ := exists_inv_mul_mapValue_integerFrobenius_eq 𝒢 h𝒢 y⁻¹
  have hι (b : 𝒪[Breve E]) : ι (integerFrobenius E b) = frobenius E (ι b) :=
    coe_integerFrobenius_apply b
  have hφ : r (AlgHom.mapValue ((frobenius E : Breve E →ₐ[E] Breve E).restrictScalars K)
      (r.symm (AlgHom.mapValue ι x))) =
        AlgHom.mapValue ι
          (AlgHom.mapValue ((integerFrobenius E).toAlgHom.restrictScalars R) x) := by
    refine ofConv_injective (AlgHom.ext fun a ↦ ?_)
    rw [e.restrictPointsMulEquiv_apply, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      ← e.restrictPointsMulEquiv_apply, r.apply_symm_apply]
    simp [hι]
  refine ⟨r.symm (AlgHom.mapValue ι x), r.injective ?_⟩
  rw [map_mul, hφ, ← hy, ← map_mul, r.apply_symm_apply, eq_mul_of_inv_mul_eq hx,
    inv_mul_cancel_right]

/-- **Quasi-splitness from a smooth model.** Let `K → E` be a homomorphism of fields which restricts
to a map `R → 𝒪[E]`, and let `𝒢` be a formally smooth affine group over `R` with base change
`G = Spec H` to `K`, whose fibre over the residue field of `E` is geometrically connected. Let `B`
be a Borel subgroup of `G` over an extension `L` of `K`, and let `ι : L → Breve E` be a
`K`-homomorphism such that the Frobenius of `Breve E` restricts to an endomorphism `σ` of `L`.
Suppose that `σ(B)` is the conjugate of `B` by a point `g ∈ G(L)` whose image `ι(g)` is integral on
generators of the coordinate ring of `𝒢`. Then `G` has a Borel subgroup over `E`. -/
theorem exists_isBorel_of_mapScalarsHopfIdeal_eq_conjugate {K : Type u} [Field K] [Algebra R K]
    [Algebra K E] [Algebra R 𝒪[E]]
    (hR : ∀ r, algebraMap K E (algebraMap R K r) = algebraMap R 𝒪[E] r)
    (𝒢 : _root_.CommHopfAlgCat.{u} R) [Algebra.FormallySmooth R 𝒢]
    (h𝒢 : geometricallyConnectedCommHopfAlgProperty 𝓀[E]
      (CommHopfAlgCat.baseChange (K := 𝓀[E]) 𝒢))
    {H : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K H] (e : K ⊗[R] 𝒢 ≃ₐc[K] H)
    {s : Set 𝒢} (hs : Algebra.adjoin R s = ⊤) {L : Type u} [Field L] [Algebra K L]
    {B : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)}
    (hB : HopfIdeal.IsBorel L (CommHopfAlgCat.baseChange (K := L) H) B) {ι : L →ₐ[K] Breve E}
    {σ : L →ₐ[K] L}
    (hσ : ((frobenius E : Breve E →ₐ[E] Breve E).restrictScalars K).comp ι = ι.comp σ)
    {g : WithConv (H →ₐ[K] L)}
    (hg : CommHopfAlgCat.mapScalarsHopfIdeal σ B = B.conjugate (AlgHom.baseChangePointsMulEquiv g))
    (hgs : ∀ a ∈ s, ι (g.ofConv (e (1 ⊗ₜ[R] a))) ∈ 𝒪[Breve E]) :
    ∃ I : HopfIdeal E (CommHopfAlgCat.baseChange (K := E) H),
      HopfIdeal.IsBorel E (CommHopfAlgCat.baseChange (K := E) H) I := by
  obtain ⟨h, hh⟩ := exists_mapValue_frobenius_mul_eq hR 𝒢 h𝒢 e hs (c := AlgHom.mapValue ι g)
    fun a ha ↦ by
      rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
      exact hgs a ha
  refine (hB.mapScalarsHopfIdeal ι).exists_isBorel_of_mapScalarsHopfIdeal_eq_conjugate
    (φ := frobenius E) (fun x ↦ (frobenius_eq_self_iff (E := E)).mp) ?_ hh
  rw [CommHopfAlgCat.mapScalarsHopfIdeal_mapScalarsHopfIdeal, hσ,
    ← CommHopfAlgCat.mapScalarsHopfIdeal_mapScalarsHopfIdeal, hg,
    CommHopfAlgCat.mapScalarsHopfIdeal_conjugate]

end TauCeti.MaxUnramifiedCompletion
