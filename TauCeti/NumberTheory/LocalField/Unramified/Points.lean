/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Form
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.GroupTheory.FixedSubgroup.Coset
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.RingTheory.LocalRing.Frobenius.Lift
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Rational points as Frobenius fixed points over `Breve E`

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension and `σ = TauCeti.MaxUnramifiedCompletion.frobenius E` its arithmetic Frobenius. For an
affine `E`-scheme `X = Spec A`, the Frobenius acts on `X(Breve E) = Hom_E(A, Breve E)` by
`x ↦ σ ∘ x`. Since the fixed field of `σ` is `E`
(`TauCeti.MaxUnramifiedCompletion.fixedPoints_frobenius`), a point is fixed by this action exactly
when all its values lie in `E`, that is, exactly when it comes from `X(E)`:
`X(E) = X(Breve E)^σ`. The same holds integrally: for an `𝒪[E]`-algebra `A`, the
`𝒪[Breve E]`-valued points fixed by `σ` are the `𝒪[E]`-valued points, because the fixed ring of
`σ` on `𝒪[Breve E]` is `𝒪[E]` (`TauCeti.MaxUnramifiedCompletion.fixedPoints_integerFrobenius`).

For an affine group `G = Spec H`, the action of `σ` is the group endomorphism
`AlgHom.mapValue σ` of `G(Breve E)`, continuous for the point topology
(`AlgHom.continuous_mapValue` with `TauCeti.MaxUnramifiedCompletion.continuous_frobenius`). Its
fixed subgroup is the image of `G(E)`. Since `E` is a closed subfield of `Breve E`
(`TauCeti.MaxUnramifiedCompletion.isClosedEmbedding_algebraMap`), the inclusion `G(E) → G(Breve E)`
is a closed embedding (`AlgHom.isClosedEmbedding_mapValue`), so `G(E)` is isomorphic to that fixed
subgroup as a topological group. In the same way the integral points `𝒢(𝒪[E])` of an affine group
over `𝒪[E]` are the `σ`-fixed points of `𝒢(𝒪[Breve E])`. This is how rational and integral points
of a group over a local field are recovered from its points over `Breve E`, the setting of the
Iwahori–Weyl group and the Kottwitz homomorphism.

For a form of `G` which is twisted by an automorphism `γ` of `G`, the endomorphism `x ↦ σ ∘ x ∘ γ⁻¹`
of `G(Breve E)` takes the place of `x ↦ σ ∘ x`: its fixed points are the rational points of the form
(`BialgEquiv.fixedPointsContinuousMulEquiv`).

## Main definitions

* `BialgEquiv.twistedFrobenius`: the endomorphism `x ↦ σ ∘ x ∘ γ⁻¹` of `G(Breve E)` for an
  automorphism `γ` of `G`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.range_ofId_comp`,
  `TauCeti.MaxUnramifiedCompletion.range_ofId_comp_integer`: the points of an affine scheme with
  values in `E` (respectively `𝒪[E]`) are the points with values in `Breve E` (respectively
  `𝒪[Breve E]`) fixed by `σ`.
* `TauCeti.MaxUnramifiedCompletion.range_mapValue_ofId`,
  `TauCeti.MaxUnramifiedCompletion.range_mapValue_ofId_integer`: for an affine group, the image of
  `G(E)` in `G(Breve E)` (respectively of `𝒢(𝒪[E])` in `𝒢(𝒪[Breve E])`) is the subgroup fixed by
  `σ`.
* `TauCeti.MaxUnramifiedCompletion.rationalPointsContinuousMulEquiv`: `G(E) ≃ G(Breve E)^σ` as
  topological groups, with `coe_rationalPointsContinuousMulEquiv` and
  `algebraMap_rationalPointsContinuousMulEquiv_symm_apply_apply` describing it and its inverse.
* `TauCeti.MaxUnramifiedCompletion.fixedSubgroup_map_frobenius`,
  `TauCeti.MaxUnramifiedCompletion.comap_range_map_algebraMap_integer`: the same for matrices,
  `GL_n(Breve E)^σ = GL_n(E)` and `GL_n(E) ∩ GL_n(𝒪[Breve E]) = GL_n(𝒪[E])`.
* `TauCeti.MaxUnramifiedCompletion.surjOn_inv_mul_map_frobenius_range_map_algebraMap`: Lang's
  theorem for `GL_n(𝒪[Breve E])`.
* `TauCeti.MaxUnramifiedCompletion.instGroupPointsBaseChange`: the group of points of `G_{Breve E}`,
  as a scoped instance.

## References

* X. He, *Cocenters of p-adic groups, I: Newton decomposition*, Forum Math. Pi 6 (2018), e2,
  §4.3.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §1.1.
-/

public section

open ValuativeRel AlgHom Matrix
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-! ### Points of affine schemes -/

/-- **Rational points are the Frobenius-fixed points.** For an affine `E`-scheme `X = Spec A`, a
point with values in `Breve E` comes from a point with values in `E` exactly when it is fixed by
the arithmetic Frobenius `σ`: `X(E) = X(Breve E)^σ`. -/
theorem range_ofId_comp (A : Type*) [Semiring A] [Algebra E A] :
    Set.range (fun x : A →ₐ[E] E ↦ (Algebra.ofId E (Breve E)).comp x) =
      {x : A →ₐ[E] Breve E | (frobenius E : Breve E →ₐ[E] Breve E).comp x = x} :=
  AlgHom.range_comp_left_eq_fixedPoints _ (algebraMap E (Breve E)).injective
    (fixedPoints_frobenius E)

-- The integral statements use `(integerFrobenius E).toAlgHom`: elaborating the coercion of
-- `integerFrobenius E` to `𝒪[Breve E] →ₐ[𝒪[E]] 𝒪[Breve E]` exceeds the default instance-search
-- budget.
/-- **Integral points are the Frobenius-fixed integral points.** For an affine `𝒪[E]`-scheme
`𝒳 = Spec A`, a point with values in `𝒪[Breve E]` comes from a point with values in `𝒪[E]` exactly
when it is fixed by the arithmetic Frobenius `σ`: `𝒳(𝒪[E]) = 𝒳(𝒪[Breve E])^σ`. -/
theorem range_ofId_comp_integer (A : Type*) [Semiring A] [Algebra 𝒪[E] A] :
    Set.range (fun x : A →ₐ[𝒪[E]] 𝒪[E] ↦ (Algebra.ofId 𝒪[E] 𝒪[Breve E]).comp x) =
      {x : A →ₐ[𝒪[E]] 𝒪[Breve E] | (integerFrobenius E).toAlgHom.comp x = x} :=
  AlgHom.range_comp_left_eq_fixedPoints _ Valuation.HasExtension.algebraMap_injective
    (fixedPoints_integerFrobenius E)

/-! ### Points of affine groups -/

/-- **Rational points of a group are the Frobenius-fixed points.** For an affine group
`G = Spec H` over `E`, the image of `G(E)` in `G(Breve E)` is the subgroup fixed by the
arithmetic Frobenius `mapValue σ`. -/
theorem range_mapValue_ofId (H : Type*) [Semiring H] [HopfAlgebra E H] :
    (mapValue (H := H) (Algebra.ofId E (Breve E))).range =
      fixedSubgroup (G := WithConv (H →ₐ[E] Breve E))
        (mapValue (frobenius E : Breve E →ₐ[E] Breve E)) :=
  SetLike.ext fun _ ↦
    mem_mrange_mapValue_iff_mapValue_eq (algebraMap E (Breve E)).injective
      (fixedPoints_frobenius E)

/-- **Integral points of a group are the Frobenius-fixed integral points.** For an affine group
`𝒢 = Spec H` over `𝒪[E]`, the image of `𝒢(𝒪[E])` in `𝒢(𝒪[Breve E])` is the subgroup fixed by the
arithmetic Frobenius. -/
theorem range_mapValue_ofId_integer (H : Type*) [Semiring H] [HopfAlgebra 𝒪[E] H] :
    (mapValue (H := H) (Algebra.ofId 𝒪[E] 𝒪[Breve E])).range =
      fixedSubgroup (G := WithConv (H →ₐ[𝒪[E]] 𝒪[Breve E]))
        (mapValue (integerFrobenius E).toAlgHom) :=
  SetLike.ext fun _ ↦
    mem_mrange_mapValue_iff_mapValue_eq Valuation.HasExtension.algebraMap_injective
      (fixedPoints_integerFrobenius E)

variable (H : Type*) [Semiring H] [HopfAlgebra E H]

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
/-- The identity commutes with the trivial automorphism of the scalars. -/
private theorem refl_symm_one_tmul (h : H) :
    (BialgEquiv.refl E (E ⊗[E] H)).symm (1 ⊗ₜ BialgEquiv.refl E H h) =
      (1 : E ≃ₐ[E] E) • (BialgEquiv.refl E (E ⊗[E] H)).symm (1 ⊗ₜ h) := by
  -- The inverse of the identity equivalence is the identity by definition.
  change (1 : E) ⊗ₜ[E] h = (1 : E ≃ₐ[E] E) • ((1 : E) ⊗ₜ[E] h)
  rw [TensorProduct.smul_tmul', AlgEquiv.smul_def, map_one]

/-- **`G(E) = G(Breve E)^σ` as topological groups.** For an affine group `G = Spec H` over `E`,
the inclusion `G(E) → G(Breve E)` is an isomorphism of topological groups onto the subgroup fixed
by the arithmetic Frobenius, for the point topologies. -/
noncomputable def rationalPointsContinuousMulEquiv :
    WithConv (H →ₐ[E] E) ≃ₜ*
      fixedSubgroup (G := WithConv (H →ₐ[E] Breve E))
        (mapValue (frobenius E : Breve E →ₐ[E] Breve E)) :=
  -- On elements, `Algebra.ofId` is `algebraMap`, the coercion of `frobenius E` to a homomorphism is
  -- `frobenius E`, and the automorphism `1` is the identity, all by definition. Also the homomorphism
  -- underlying `ContinuousMulEquiv.refl` is the identity by definition.
  ((BialgEquiv.refl E (E ⊗[E] H)).fixedPointsContinuousMulEquiv (σ := 1)
    (γ := BialgEquiv.refl E H) (j := Algebra.ofId E (Breve E))
    (φ := (frobenius E : Breve E →ₐ[E] Breve E)) (refl_symm_one_tmul E H)
    (fun s ↦ (frobenius E).commutes s) (isClosedEmbedding_algebraMap E).isEmbedding
    (fixedPoints_frobenius E)).trans <|
      (ContinuousMulEquiv.refl _).ofSubgroups _ _ <| (Subgroup.map_id _).trans <|
        congrArg _ (BialgEquiv.twistedMapValue_refl _)

/-- The isomorphism `rationalPointsContinuousMulEquiv` is the inclusion of `G(E)` into
`G(Breve E)`. -/
@[simp]
theorem coe_rationalPointsContinuousMulEquiv (x : WithConv (H →ₐ[E] E)) :
    (rationalPointsContinuousMulEquiv E H x : WithConv (H →ₐ[E] Breve E)) =
      mapValue (Algebra.ofId E (Breve E)) x := by
  simp only [rationalPointsContinuousMulEquiv, ContinuousMulEquiv.trans_apply]
  -- `ContinuousMulEquiv.refl` acts as the identity by definition.
  refine (ContinuousMulEquiv.coe_ofSubgroups_apply _ _ _).trans <|
    (BialgEquiv.coe_fixedPointsContinuousMulEquiv _ _ _ _ _ x).trans ?_
  rw [BialgEquiv.formPointsHom_apply, BialgEquiv.formPointsMulEquiv_refl, MulEquiv.refl_apply]

/-- The inverse of `rationalPointsContinuousMulEquiv` sends a Frobenius-fixed point of
`G(Breve E)` to the point of `G(E)` whose values map to its values in `Breve E`. -/
@[simp]
theorem algebraMap_rationalPointsContinuousMulEquiv_symm_apply_apply
    (y : fixedSubgroup (G := WithConv (H →ₐ[E] Breve E))
      (mapValue (frobenius E : Breve E →ₐ[E] Breve E))) (h : H) :
    algebraMap E (Breve E) (((rationalPointsContinuousMulEquiv E H).symm y).ofConv h) =
      (y : WithConv (H →ₐ[E] Breve E)).ofConv h := by
  conv_rhs => rw [← (rationalPointsContinuousMulEquiv E H).apply_symm_apply y]
  rw [coe_rationalPointsContinuousMulEquiv, mapValue_apply, WithConv.ofConv_toConv,
    AlgHom.comp_apply, Algebra.ofId_apply]

/-- The group of points of `G_{Breve E}`. This is the general instance
`AlgHom.convGroupOfSemiring`, which instance search does not find: the two algebra structures on
`Breve E ⊗[E] H` agree only after unfolding the field structure of the completion `Breve E`. -/
noncomputable scoped instance instGroupPointsBaseChange (B : Type*) [CommSemiring B]
    [Algebra (Breve E) B] : Group (WithConv (Breve E ⊗[E] H →ₐ[Breve E] B)) :=
  AlgHom.convGroupOfSemiring (R := Breve E) (H := Breve E ⊗[E] H)

/-! ### Invertible matrices -/

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The inclusion `GL_n(𝒪[Breve E]) → GL_n(Breve E)` commutes with the arithmetic Frobenius, acting
entrywise. -/
@[simp]
theorem map_algebraMap_map_integerFrobenius (g : GL ι 𝒪[Breve E]) :
    GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E))
        (GeneralLinearGroup.map (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]) g) =
      GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E)
        (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E)) g) := by
  ext i j
  simp [Algebra.algebraMap_ofSubsemiring_apply]

/-- **`GL_n(E) = GL_n(Breve E)^σ`.** An invertible matrix over `Breve E` is fixed by the arithmetic
Frobenius, acting entrywise, exactly when it comes from `GL_n(E)`. -/
theorem fixedSubgroup_map_frobenius :
    fixedSubgroup (GeneralLinearGroup.map (n := ι) (frobenius E : Breve E →+* Breve E)) =
      (GeneralLinearGroup.map (n := ι) (algebraMap E (Breve E))).range :=
  RingHom.fixedSubgroup_map_eq_range_map _ (algebraMap E (Breve E)).injective _
    (by
      ext x
      rw [Function.mem_fixedPoints_iff, RingHom.coe_coe, frobenius_eq_self_iff])

/-- An invertible matrix over `E` comes from `GL_n(𝒪[E])` exactly when its image over `Breve E`
comes from `GL_n(𝒪[Breve E])`. -/
theorem comap_range_map_algebraMap_integer :
    (GeneralLinearGroup.map (n := ι) (algebraMap 𝒪[Breve E] (Breve E))).range.comap
        (GeneralLinearGroup.map (algebraMap E (Breve E))) =
      (GeneralLinearGroup.map (n := ι) (algebraMap 𝒪[E] E)).range := by
  ext g
  rw [Subgroup.mem_comap, Algebra.algebraMap_ofSubring, Algebra.algebraMap_ofSubring,
    GeneralLinearGroup.map_mem_range_map_subtype_iff 
      fun _ ↦ algebraMap_mem_integer_breve_iff (E := E)]

/-- The arithmetic Frobenius, acting entrywise on `GL_n(Breve E)`, maps `GL_n(𝒪[Breve E])` into
itself. -/
theorem mapsTo_map_frobenius_range_map_algebraMap :
    Set.MapsTo (GeneralLinearGroup.map (n := ι) (frobenius E : Breve E →+* Breve E))
      (GeneralLinearGroup.map (n := ι) (algebraMap 𝒪[Breve E] (Breve E))).range
      (GeneralLinearGroup.map (n := ι) (algebraMap 𝒪[Breve E] (Breve E))).range := by
  rintro _ ⟨g, rfl⟩
  exact ⟨_, map_algebraMap_map_integerFrobenius E ι g⟩

/-- **Lang's theorem for `GL_n(𝒪[Breve E])`.** Every element of `GL_n(𝒪[Breve E])` is of the form
`x⁻¹ * σ x` with `x ∈ GL_n(𝒪[Breve E])`, for the arithmetic Frobenius `σ` acting entrywise. -/
theorem surjOn_inv_mul_map_frobenius_range_map_algebraMap :
    Set.SurjOn
      (fun x ↦ x⁻¹ * GeneralLinearGroup.map (n := ι) (frobenius E : Breve E →+* Breve E) x)
      (GeneralLinearGroup.map (n := ι) (algebraMap 𝒪[Breve E] (Breve E))).range
      (GeneralLinearGroup.map (n := ι) (algebraMap 𝒪[Breve E] (Breve E))).range := by
  obtain ⟨p, f, -, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  exact MonoidHom.surjOn_inv_mul_map_range _ _ _
    (fun g ↦ (map_algebraMap_map_integerFrobenius E ι g).symm)
    (IsLocalRing.surjective_commutatorMap_generalLinearGroup_map ι (IsNoetherian.noetherian _)
      hf hφ)

end TauCeti.MaxUnramifiedCompletion

/-! ### The twisted Frobenius -/

namespace BialgEquiv

open TauCeti TauCeti.MaxUnramifiedCompletion

variable {k H : Type*} [Field k] [Semiring H] [Bialgebra k H] (γ : H ≃ₐc[k] H)
  (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E]

/-- The endomorphism `x ↦ σ ∘ x ∘ γ⁻¹` of the points of `G = Spec H` with values in `Breve E`, where
`σ` is the arithmetic Frobenius and `γ` is an automorphism of `G`. Here `G` is defined over a
subfield `k` of `E`. -/
noncomputable def twistedFrobenius :
    WithConv (H →ₐ[k] Breve E) →* WithConv (H →ₐ[k] Breve E) :=
  γ.twistedMapValue ((MaxUnramifiedCompletion.frobenius E).restrictScalars k).toAlgHom

/-- The twisted Frobenius is an instance of `BialgEquiv.twistedMapValue`. -/
theorem twistedFrobenius_def :
    γ.twistedFrobenius E =
      γ.twistedMapValue ((MaxUnramifiedCompletion.frobenius E).restrictScalars k).toAlgHom :=
  (rfl)

@[simp]
theorem twistedFrobenius_apply (x : WithConv (H →ₐ[k] Breve E)) (h : H) :
    (γ.twistedFrobenius E x).ofConv h =
      MaxUnramifiedCompletion.frobenius E (x.ofConv (γ.symm h)) := by
  rw [twistedFrobenius_def, twistedMapValue_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.restrictScalars_apply]

variable {γ E} in
/-- A point `x` is fixed by the twisted Frobenius exactly when `x ∘ γ = σ ∘ x`. -/
@[simp]
theorem twistedFrobenius_eq_self_iff {x : WithConv (H →ₐ[k] Breve E)} :
    γ.twistedFrobenius E x = x ↔
      ∀ h, x.ofConv (γ h) = MaxUnramifiedCompletion.frobenius E (x.ofConv h) := by
  simp only [twistedFrobenius_def, twistedMapValue_eq_self_iff, AlgEquiv.coe_toAlgHom,
    AlgEquiv.restrictScalars_apply]

end BialgEquiv
