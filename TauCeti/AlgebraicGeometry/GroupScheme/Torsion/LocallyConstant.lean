/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts
public import Mathlib.Analysis.Normed.Field.Lemmas
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.FiniteEtale.LocallyConstant
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Finite

/-!
# Torsion of group schemes is locally constant in the analytic topology

Let `L` be a complete normed field, for instance a finite extension of `ℚ_[r]`, which is an algebra
over a ring `k`, let `X` be a scheme over `k`, and let `G` be a smooth proper commutative group
scheme over `X`. For an integer `n` which is nonzero in `L`, the `n`-torsion of the fibre `G_x` at
an `L`-point `x` is locally constant in `x` for the analytic topology on `X(L)`: for `x` near `x₀`
there is an isomorphism `G_x[n] ≅ G_x₀[n]` of group schemes over `L`. The residue characteristic of
`L` may divide `n`: only the image of `n` in `L` matters, since `G[n]` is finite étale over the
locus of `X` where `n` is invertible.

No trivialization of `G[n]` over `X`, nor over a neighbourhood, is asserted: the isomorphisms are
chosen for each `x` separately.

## Main results

* `TauCeti.GroupScheme.eventually_nonempty_torsion_iso`: the torsion of the fibres of a smooth
  proper commutative group scheme is locally constant.

For abelian schemes, together with the Galois action on torsion points, see
`TauCeti/AlgebraicGeometry/AbelianScheme/TorsionLocallyConstant.lean`.

## References

* OpenAI, [*Modularity of elliptic curves over imaginary quadratic
  fields*](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  Lemma 7.1, for abelian schemes.
-/

public section

open AlgebraicGeometry CategoryTheory Topology
open scoped CategoryTheory.Over TauCeti.SchemePointTopology

universe u

namespace TauCeti

open SchemePointTopology

variable {L : Type u} [NormedField L] [CompleteSpace L] {k : Type u} [CommRing k]
  [Algebra k L] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

omit [CompleteSpace L] in
/-- Every point of `X(L)` lies in an affine open chart `Spec A` on which a given integer `n`,
nonzero in `L`, is invertible. -/
private theorem exists_chartPoint_eq_and_isUnit {n : ℤ} (hn : (n : L) ≠ 0)
    (x₀ : Points (R := L) f) :
    ∃ (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X) (hi : i ≫ f = Spec.algebraMap k A)
      (_ : IsOpenImmersion i) (a₀ : A →ₐ[k] L), chartPoint f A i hi a₀ = x₀ ∧ IsUnit (n : A) := by
  obtain ⟨A, i, hi, _, a₀, rfl⟩ := exists_mem_range_chartPoint f x₀
  -- Shrink a chart `Spec A` to the principal open `Spec A[1/n]`.
  let φ : A →ₐ[k] Localization.Away (n : A) := IsScalarTower.toAlgHom k A _
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    inferInstanceAs (IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (n : A))))))
  have hn₀ : IsUnit (a₀ (n : A)) := by simpa using hn
  let b₀ : Localization.Away (n : A) →ₐ[k] L := IsLocalization.Away.liftAlgHom (n : A) hn₀
  have hb₀ : b₀.comp φ = a₀ := AlgHom.ext fun a ↦ IsLocalization.Away.lift_eq (n : A) hn₀ a
  refine ⟨.of k (Localization.Away (n : A)), Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i, ?_,
    inferInstance, b₀, ?_, ?_⟩
  · rw [Category.assoc, hi]
    exact Spec.map_algHom_comp_map_algebraMap φ
  · exact (chartPoint_spec_map_comp f (A := .of k (Localization.Away (n : A))) (C := A) i hi φ _
      b₀).trans (congrArg _ hb₀)
  · simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (n : A)) (n : A)

/-- **The torsion of a smooth proper commutative group scheme is locally constant.** Let `X` be a
scheme over a ring `k`, let `L` be a complete normed field which is a `k`-algebra, and let `n` be an
integer which is nonzero in `L`. For `x` near `x₀` in `X(L)`, the `n`-torsion of the fibre at `x` of
a smooth proper commutative group scheme over `X` is isomorphic, as a group scheme over `L`, to that
of the fibre at `x₀`. -/
theorem GroupScheme.eventually_nonempty_torsion_iso (G : CommGrp (Over X)) [Smooth G.X.hom]
    [IsProper G.X.hom] {n : ℤ} (hn : (n : L) ≠ 0) (x₀ : Points (R := L) f) :
    ∀ᶠ x in 𝓝 x₀, Nonempty (torsion ((Over.pullback x.val).mapCommGrp.obj G) n ≅
      torsion ((Over.pullback x₀.val).mapCommGrp.obj G) n) := by
  -- Over a chart `i : Spec A ⟶ X` on which `n` is invertible the torsion of `G` is finite étale.
  obtain ⟨A, i, hi, _, a₀, rfl, hA⟩ := exists_chartPoint_eq_and_isUnit hn x₀
  let G' := (Over.pullback i).mapCommGrp.obj G
  -- The group scheme underlying `G'` is the base change of the one underlying `G` by definition.
  have : Smooth G'.X.hom := smooth_pullback_mapGrp_obj_X_hom i G.toGrp
  have : IsProper G'.X.hom := isProper_pullback_mapGrp_obj_X_hom i G.toGrp
  have hn' := (CommRingCat.isUnit_intCast_ΓSpec_iff (.of A) n).mpr hA
  obtain ⟨_, _⟩ : IsFinite ((Over.pullback i).mapGrp.obj (torsion G n)).X.hom ∧
      Etale ((Over.pullback i).mapGrp.obj (torsion G n)).X.hom :=
    (finiteEtaleSchemeProperty_iff _).mp <| (finiteEtaleSchemeProperty _).prop_of_iso
      ((Grp.forget _).mapIso (torsionBaseChangeIso G i n).symm) <|
      (finiteEtaleSchemeProperty_iff _).mpr
        ⟨isFinite_torsion_hom_of_isUnit G' hn', etale_torsion_hom_of_isUnit G' hn'⟩
  filter_upwards [FiniteEtaleScheme.eventually_nonempty_mapGrp_overPullback_iso_chartPoint
    (torsion G n) A i hi a₀] with x ⟨e⟩
  exact ⟨(torsionBaseChangeIso G x.val n).symm ≪≫ e ≪≫ torsionBaseChangeIso G _ n⟩

end TauCeti
