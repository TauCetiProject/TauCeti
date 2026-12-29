/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.TensorGeneration
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProductResolution

/-!
# Tensor generation for powers of extensions of a finite group by a diagonalizable group

Let `L` be a split extension of a finite group `Γ` by the diagonalizable group `D(G)` of a
commutative group `G`, over a commutative ring `R`; for example `L = D(G) ⋊ Γ`. We show that the
tensor powers of a representation `U` of `L` give enough free comodules
(`TauCeti.FGComoduleCat.ContainsEnoughFree`), under the conditions on `U` of
`TauCeti.ConstantGroup.IsSplitExtension.exists_isLeftResolution_tensorPowRetractHull`. Since that
property passes to finite products of groups and to extensions of scalars, this gives resolutions of
the representations of the powers `L^I`, over all `R`-algebras, by finite sums of exterior products
of representations of `L` over `R`. These are retracts of finite sums of tensor powers of a single
representation of `L^I` over `R`.

For a finite `Γ`-stable set `T` of characters let `τ` be the functional on functions on `L` which
restricts a function to `D(G)` and sums its coefficients at the characters in `T`. It acts on every
representation `M` of `L` as the projection onto the weights in `T`. This projection commutes with
`L`, because `T` is stable under `Γ`. So its image `D` on the coordinate ring of `L` is a split
finite subcoalgebra, and the comodules over `D` are the representations of `L` with weights in `T`.
A finite free `D`-comodule `F` is a quotient of a retract `E` of a sum of tensor powers of `U`, such
that the weights of `E` occur in `F`. So `E` is also a `D`-comodule, and `F` is a retract of `E`.

## Main results

* `TauCeti.ConstantGroup.IsSplitExtension.containsEnoughFree_tensorPowRetractHull`: the criterion
  for the tensor powers of `U` to give enough free comodules.
* `TauCeti.ConstantGroup.IsSplitExtension.exists_containsEnoughFree_tensorPowRetractHull`: the
  existence of such a `U` on a finite projective module, if `G` is finitely generated.
* `TauCeti.ConstantGroup.exists_forall_exists_isLeftResolution_tensorPower_semidirectProduct`:
  resolutions for the powers of `D(G) ⋊ Γ` by finite sums of exterior products.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), Section IX.2 and the proof of
  Proposition IX.5.1.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11 and I.3.
-/

public section

open CategoryTheory Limits TensorProduct WithConv TauCeti.Comodule TauCeti.FGComoduleCat

universe u v w x

namespace TauCeti.ConstantGroup

variable {R : Type u} [CommRing R] {C : Type v} [CommRing C] [HopfAlgebra R C] {G : Type w}

/-- The functional on functions on `L` which sums the coefficients at the characters in `T` of the
restriction to `D(G)`. -/
private noncomputable def weightSum [Monoid G] (f : C →ₐc[R] MonoidAlgebra R G) (T : Finset G) :
    WithConv (C →ₗ[R] R) :=
  f.toCoalgHom.convPrecomp (toConv (∑ g ∈ T, monoidCoeff R G g))

section Monoid

variable [Monoid G] {f : C →ₐc[R] MonoidAlgebra R G} {T : Finset G}
  {M : Type*} [AddCommGroup M] [Module R M] [Comodule R C M]

/-- The functional `weightSum f T` is the sum of the coefficient functionals for the elements of
`T`. -/
private theorem weightSum_eq_sum :
    weightSum f T = ∑ g ∈ T, f.toCoalgHom.convPrecomp (toConv (monoidCoeff R G g)) := by
  rw [weightSum, toConv_sum, map_sum]

/-- The functional `weightSum f T` is idempotent for convolution. -/
private theorem isIdempotentElem_weightSum : IsIdempotentElem (weightSum f T) := by
  rw [weightSum_eq_sum]
  exact (DiagonalizableGroup.orthogonalIdempotents_convPrecomp_monoidCoeff
    f.toCoalgHom).isIdempotentElem_sum

/-- The functional `weightSum f T` acts on vectors of weight `g` as the identity if `g ∈ T`, and as
zero otherwise. -/
private theorem convolutionAction_weightSum_of_mem [DecidableEq G] {g : G} {m : M}
    (hm : m ∈ DiagonalizableGroup.weightSpace M f.toCoalgHom g) :
    convolutionAction (weightSum f T) m = if g ∈ T then m else 0 := by
  rw [weightSum, DiagonalizableGroup.convolutionAction_convPrecomp_of_mem_weightSpace hm]
  simp [Finsupp.single_apply, ite_smul]

/-- The weights of `M` lie in `T` if and only if `weightSum f T` acts as the identity. -/
private theorem hasWeightsIn_iff_weightSum (M : FGComoduleCat.{u, v, x} R C) :
    HasWeightsIn R G ((corestrict f.toCoalgHom).obj M) T ↔
      ∀ m : M, convolutionAction (weightSum f T) m = m := by
  classical
  refine ⟨fun h m ↦ ?_, fun h ↦ hasWeightsIn_iff.mpr fun g hg ↦
    (Submodule.eq_bot_iff _).mpr fun m hm ↦ ?_⟩
  · -- The comodule `(corestrict f.toCoalgHom).obj M` is by definition `M` with the comodule
    -- structure `Corestrict f.toCoalgHom`.
    have hg (g : G) :
        convolutionAction (M := M) (f.toCoalgHom.convPrecomp (toConv (monoidCoeff R G g))) m =
          weightProj R G ((corestrict f.toCoalgHom).obj M) g m :=
      LinearMap.congr_fun
        (DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff M f.toCoalgHom g) m
    rw [weightSum_eq_sum, map_sum, LinearMap.sum_apply]
    exact (Finset.sum_congr rfl fun g _ ↦ hg g).trans
      (HasWeightsIn.sum_weightProj (V := (corestrict f.toCoalgHom).obj M) h m)
  · rw [← DiagonalizableGroup.weightSpace_eq_weightSpace_corestrict_obj] at hm
    exact (h m).symm.trans
      ((convolutionAction_weightSum_of_mem (M := M) hm).trans (ite_eq_right hg))

end Monoid

namespace IsSplitExtension

variable [CommMonoid G] {Γ : Type*} [Group Γ] [Finite Γ] [MulAction Γ G]
  {f : C →ₐc[R] MonoidAlgebra R G} {s : Γ →* WithConv (C →ₐ[R] R)}
  (h : IsSplitExtension f s (.ofMulAction R Γ G)) {T : Finset G}

include h

/-- For a `Γ`-stable finite set `T`, the action of `weightSum f T` commutes with `L`. -/
private theorem coact_weightSum (hT : ∀ (γ : Γ), ∀ g ∈ T, γ • g ∈ T) {M : Type*} [AddCommGroup M]
    [Module R M] [Comodule R C M] (m : M) :
    coact (R := R) (C := C) (convolutionAction (weightSum f T) m) =
      (convolutionAction (weightSum f T)).rTensor C (coact (R := R) (C := C) m) := by
  have hΓ (γ : Γ) : convolutionAction (weightSum f T) ∘ₗ basePointsRepresentation (H := C) M (s γ) =
      basePointsRepresentation (H := C) M (s γ) ∘ₗ convolutionAction (weightSum f T) := by
    ext m
    simp only [weightSum_eq_sum, map_sum, LinearMap.comp_apply, LinearMap.sum_apply]
    refine (Finset.sum_equiv (MulAction.toPerm γ) (fun g ↦ ⟨hT γ g, fun hg ↦ ?_⟩) fun g _ ↦
      (h.convolutionAction_convPrecomp_monoidCoeff_smul_basePointsRepresentation γ g m).symm).symm
    simpa using hT γ⁻¹ _ hg
  let F := h.homOfCommute (convolutionAction (weightSum f T)) (LinearMap.ext fun m ↦
    (DiagonalizableGroup.corestrictCoact_convolutionAction_convPrecomp f.toCoalgHom _ m).symm) hΓ
  have hF : F.toLinearMap = convolutionAction (weightSum f T) :=
    LinearMap.ext (h.homOfCommute_apply _ _ _)
  have := F.map_coact_apply m
  rw [hF, h.homOfCommute_apply] at this
  exact this.symm

omit [Finite Γ] in
/-- On the coset of `γ`, a function of weight `g` on `L` is a multiple of the character `γ • g`. -/
private theorem restrictMulRight_of_mem_weightSpace {g : G} {x : C}
    (hx : x ∈ DiagonalizableGroup.weightSpace C f.toCoalgHom g) (γ : Γ) :
    ∃ r : R, f.restrictMulRight (s γ) x = MonoidAlgebra.single (γ • g) r := by
  have h₁ := h.map_restrictMulRight_comul γ 1 x
  have hx' : (f : C →ₐ[R] MonoidAlgebra R G).toLinearMap.lTensor C (Coalgebra.comul (R := R) x) =
      x ⊗ₜ MonoidAlgebra.single g 1 := DiagonalizableGroup.mem_weightSpace.mp hx
  rw [map_one, BialgHom.restrictMulRight_one, mul_one, ← LinearMap.map_comp_lTensor,
    LinearMap.comp_apply, hx', map_tmul, Representation.ofMulAction_single] at h₁
  have h₂ := congrArg (fun t ↦ TensorProduct.lid R _ (Coalgebra.counit.rTensor _ t)) h₁
  simp only [Coalgebra.rTensor_counit_comul, LinearMap.rTensor_tmul, lid_tmul, one_smul] at h₂
  exact ⟨_, h₂.symm.trans (MonoidAlgebra.smul_single' _ _ _)⟩

/-- The functions on `L` which have only weights in `T` form a finitely generated module. -/
private theorem fg_range_weightSum :
    (LinearMap.range (convolutionAction (M := C) (weightSum f T))).FG := by
  classical
  let := Fintype.ofFinite Γ
  let P : Module.End R C := convolutionAction (weightSum f T)
  -- The function which is the character `γ • g` on the coset of `γ`, and `0` elsewhere.
  let b (p : Γ × T) : C :=
    h.isRightTransversal.algEquiv.symm (Pi.single p.1 (MonoidAlgebra.single (p.1 • p.2.val) 1))
  have hb (x : C) : P x ∈ Submodule.span R (Set.range b) := by
    have hPx : P x = ∑ g ∈ T,
        convolutionAction (f.toCoalgHom.convPrecomp (toConv (monoidCoeff R G g))) x := by
      simp only [P, weightSum_eq_sum, map_sum, LinearMap.sum_apply]
    rw [hPx]
    refine Submodule.sum_mem _ fun g hg ↦ ?_
    choose r hr using h.restrictMulRight_of_mem_weightSpace
      (DiagonalizableGroup.convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace
        f.toCoalgHom g x)
    have : convolutionAction (f.toCoalgHom.convPrecomp (toConv (monoidCoeff R G g))) x =
        ∑ γ : Γ, r γ • b (γ, ⟨g, hg⟩) := by
      refine h.isRightTransversal.algEquiv.injective (funext fun γ ↦ ?_)
      rw [h.isRightTransversal.algEquiv_apply, hr]
      simp [b, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun γ _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  have hP : LinearMap.range P = (Submodule.span R (Set.range b)).map P := by
    refine le_antisymm ?_ LinearMap.map_le_range
    rintro - ⟨x, rfl⟩
    exact ⟨P x, hb x, LinearMap.congr_fun (isIdempotentElem_weightSum.map convolutionAction) x⟩
  exact hP ▸ (Submodule.fg_span (Set.finite_range b)).map P

omit h in
/-- Every finitely generated module of functions on `L` has only weights in some finite `Γ`-stable
set. -/
private theorem exists_le_range_weightSum (N : Submodule R C) (hN : N.FG) :
    ∃ T : Finset G, (∀ (γ : Γ), ∀ g ∈ T, γ • g ∈ T) ∧
      N ≤ LinearMap.range (convolutionAction (M := C) (weightSum f T)) := by
  classical
  let := Fintype.ofFinite Γ
  obtain ⟨S, hS⟩ := ((Submodule.fg_iff_compact N).mp hN).exists_finset_of_le_iSup
    (DiagonalizableGroup.weightSpace C f.toCoalgHom)
    (le_top.trans (DiagonalizableGroup.isInternal_weightSpace C _).submodule_iSup_eq_top.ge)
  refine ⟨(Finset.univ ×ˢ S).image fun p : Γ × G ↦ p.1 • p.2, fun γ g hg ↦ ?_,
    hS.trans (iSup₂_le fun g hg x hx ↦ ⟨x, ?_⟩)⟩
  · obtain ⟨⟨δ, g⟩, hδ, rfl⟩ := Finset.mem_image.mp hg
    exact Finset.mem_image.mpr ⟨(γ * δ, g),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp hδ).2⟩, mul_smul _ _ _⟩
  · rw [convolutionAction_weightSum_of_mem hx, ite_eq_left]
    exact Finset.mem_image.mpr ⟨(1, g), by simpa using hg, one_smul _ _⟩

end IsSplitExtension

section Generator

variable {C : Type u} [CommRing C] [HopfAlgebra R C] [CommGroup G] {Γ : Type*} [Group Γ] [Finite Γ]
  [MulAction Γ G] {f : C →ₐc[R] MonoidAlgebra R G} {s : Γ →* WithConv (C →ₐ[R] R)}
  (h : IsSplitExtension f s (.ofMulAction R Γ G))

include h

/-- **Tensor generators give enough free comodules.** Let `U` be a finitely generated representation
of `L`, such that the weights which split off `U` generate `G` as a monoid, and such that the
`Γ`-orbit of one weight vector is split off `U` freely. Then the retracts of finite sums of tensor
powers of `U` contain enough free comodules. -/
theorem IsSplitExtension.containsEnoughFree_tensorPowRetractHull (U : FGComoduleCat.{u, u, u} R C)
    {S : Set G} (hS : ∀ g ∈ S, HasSplitWeight R G ((corestrict f.toCoalgHom).obj U) g)
    (hS' : Submonoid.closure S = ⊤) {g₀ : G} (hg₀ : HasSplitOrbitWeight f s U g₀) :
    ContainsEnoughFree (tensorPowRetractHull U) := by
  have : Module.Free R C := h.free
  refine .of_exists_surjective fun N hN ↦ ?_
  obtain ⟨T, hT, hNT⟩ := exists_le_range_weightSum (Γ := Γ) (f := f) N hN
  let P : Module.End R C := convolutionAction (weightSum f T)
  have hP : IsIdempotentElem P := isIdempotentElem_weightSum.map convolutionAction
  obtain ⟨D, _, _, _, i, r, hD, hD', hr, hi⟩ := exists_coalgHom_comp_eq_of_isIdempotentElem hP
    (h.coact_weightSum hT) (coact_convolutionAction (weightSum f T)) h.fg_range_weightSum
  have hPi : P ∘ₗ i.toLinearMap = i.toLinearMap := by
    rw [← hi, LinearMap.comp_assoc]
    exact LinearMap.ext fun d ↦ congrArg i (hr d)
  refine ⟨D, _, _, _, hD, hD', i, r, hr, hNT.trans ?_, fun n ↦ ?_⟩
  · exact (congrArg LinearMap.range hi).ge.trans (LinearMap.range_comp_le_range r i.toLinearMap)
  let F : FGComoduleCat.{u, u, u} R C := (corestrict i).obj (FGComoduleCat.free R D (Fin n → R))
  obtain ⟨E, -, hE, hE', p, hp⟩ := h.exists_surjective_of_tensorPowRetractHull U hS hS' hg₀ F
  have hF (X : FGComoduleCat.{u, u, u} R D) :
      HasWeightsIn R G ((corestrict f.toCoalgHom).obj ((corestrict i).obj X)) T :=
    (hasWeightsIn_iff_weightSum _).mpr fun x ↦ convolutionAction_eq_self_iff.mpr <| by
      -- By `corestrict_obj_coact_apply`, the coaction of `x` is the image under `X ⊗ i` of its
      -- coaction over `D`.
      have hx := congrArg (fun q ↦ q.lTensor X (coact (R := R) (C := D) (M := X) x)) hPi
      exact (LinearMap.lTensor_comp_apply _ _ _ _).symm.trans hx
  have hET := (hasWeightsIn_iff_weightSum E).mp (hE'.mono (hasWeightsIn_iff_subset.mp (hF _)))
  refine ⟨E, hE, fun e ↦ ⟨r.lTensor E (coact e), ?_⟩, p, hp⟩
  rw [← LinearMap.lTensor_comp_apply, hi, convolutionAction_eq_self_iff.mp (hET e)]

/-- If `G` is finitely generated, then there is a representation `U` of `L` on a finite projective
module, such that the retracts of finite sums of tensor powers of `U` contain enough free
comodules. -/
theorem IsSplitExtension.exists_containsEnoughFree_tensorPowRetractHull [IsMulFG G] :
    ∃ U : FGComoduleCat.{u, u, u} R C, isProjective R C U ∧
      ContainsEnoughFree (tensorPowRetractHull U) := by
  obtain ⟨U, hU, n, wt, hwt, hUwt⟩ := h.exists_isProjective_forall_hasSplitOrbitWeight
  exact ⟨U, hU, h.containsEnoughFree_tensorPowRetractHull U (S := Set.range wt)
    (Set.forall_mem_range.mpr fun i ↦ (hUwt i).hasSplitWeight_corestrict_obj) hwt (hUwt 0)⟩

end Generator

/-- **Resolutions by exterior products for `(D(G) ⋊ Γ)^I`.** Let a finite group `Γ` act on a
finitely generated commutative group `G` by automorphisms, and let `I` be a finite set. There is a
single representation `U` of the group scheme `D(G) ⋊ Γ` over `R` on a finite projective module with
the following property. For every `R`-algebra `A` in the universe of `R`, every representation `V`
of `(D(G) ⋊ Γ)^I` over `A` on a finite projective module has a left resolution `K` by
representations on finite projective modules, such that:

* Each `K.X n` is `A ⊗[R] X` for a finite sum `X` of exterior products `⊠ i, M i` over `R`, where
  the `M i` are representations of `D(G) ⋊ Γ` on finite projective modules, and retracts of finite
  sums of tensor powers of `U`.
* So each `K.X n` is a retract of a finite sum of tensor powers of `A ⊗[R] W`, where `W` is the
  direct sum over `i` of the inflations of `U` along the `i`-th projection.
* For every homomorphism from a diagonalizable group to `(D(G) ⋊ Γ)^I` over `A`, for instance the
  inclusion of `D(G)^I`, only finitely many weights occur in the resolution. -/
theorem exists_forall_exists_isLeftResolution_tensorPower_semidirectProduct
    (R : Type u) [CommRing R] (Γ : Type u) [Group Γ] [Finite Γ] (G : Type u) [CommGroup G]
    [IsMulFG G] [MulDistribMulAction Γ G] (I : Type*) [Finite I] :
    letI H : CommHopfAlgCat R :=
      .of R (action (DiagonalizableGroup.monoidAlgebraAut R Γ G)).coordinateHopfAlgebra
    letI L := CommHopfAlgCat.tensorPower R H I
    ∃ U : FGComoduleCat.{u, u, u} R H, isProjective R H U ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (V : FGComoduleCat.{u, u, u} A (A ⊗[R] L)),
        isProjective A _ V →
        ∃ (K : ChainComplex (FGComoduleCat.{u, u, u} A (A ⊗[R] L)) ℕ) (ε : K.X 0 ⟶ V),
          FGComoduleCat.IsLeftResolution ε ∧
            (∀ n, isProjective A _ (K.X n) ∧
              (sumsOfExteriorProducts fun _ : I ↦ tensorPowRetractHull U ⊓ isProjective R H).map
                (FGComoduleCat.baseChange.{u, u, u, u} R L A) (K.X n) ∧
              tensorPowRetractHull ((FGComoduleCat.baseChange.{u, u, u, u} R L A).obj
                (⨁ fun i : I ↦ (corestrict
                  (CommHopfAlgCat.includeFactor R (fun _ ↦ H) i).hom.toCoalgHom).obj U))
                (K.X n)) ∧
            ∀ {X : Type*} (f : A ⊗[R] L →ₗc[A] MonoidAlgebra A X),
              ∃ S : Finset X, ∀ n, ∀ x ∉ S, DiagonalizableGroup.weightSpace (K.X n) f x = ⊥ := by
  obtain ⟨U, hU, h⟩ :=
    (isSplitExtension_semidirectProduct_monoidAlgebraAut R Γ
      G).exists_containsEnoughFree_tensorPowRetractHull
  refine ⟨U, hU, fun A _ _ V hV ↦ ?_⟩
  obtain ⟨K, ε, hε, hK, hKf⟩ := (ContainsEnoughFree.sumsOfExteriorProducts fun _ : I ↦
    h.mono (le_inf le_rfl (tensorPowRetractHull_le_iff.mpr hU))).exists_isLeftResolution_baseChange
      A V hV
  refine ⟨K, ε, hε, fun n ↦ ⟨(hK n).2, (hK n).1, ?_⟩, hKf⟩
  obtain ⟨X, hX, ⟨e⟩⟩ := (hK n).1
  exact (tensorPowRetractHull _).prop_of_iso e (tensorPowRetractHull_obj _
    (sumsOfExteriorProducts_le_tensorPowRetractHull (fun _ ↦ inf_le_left) _ hX))

end TauCeti.ConstantGroup
