/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Model
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.CharacterAction
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Convexity
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice

/-!
# The Marle–Guillemin–Sternberg model of a torus action

Near the orbit of a point `p` with stabilizer `K` and momentum value `ν`, a proper Hamiltonian
action of a Lie group `G` is modelled on `Y = G ×_K (𝔪* × V)`, with momentum map
`[g, a, v] ↦ Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)`
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_apply_eq_balancedProductInducedMomentMap`).
This file specializes the model to a commutative group `G`, such as a torus.

The coadjoint action of a commutative group is trivial, so the momentum map of `Y` is
`[g, a, v] ↦ ν + a ∘ P + μ_V(v) ∘ R`, constant along the orbits, and the fibre map is
`K`-equivariant as soon as `K` acts on `𝔪*` compatibly with `P` and on `V` by linear
symplectomorphisms. When `K` acts on the slice `V = ℂ^ι` through characters `χⱼ` with real
weights `βⱼ`, `χⱼ (exp κ) = e^{i βⱼ(κ)}`, the slice term is the momentum map of the weight model
with the weights `βⱼ ∘ R`, so that in these coordinates

`μ_Y [g, a, z] = ν + a ∘ P - ½ Σⱼ |zⱼ|² βⱼ ∘ R`.

The momentum map of `Y` then maps the neighbourhoods of every point `[g, a, z]` onto the
neighbourhoods of its value within the local cone `ν + {a ∘ P} + cone{-βⱼ ∘ R}`. When `P` vanishes
exactly on the Lie algebra `𝔨` of `K`, as in the local normal form of a torus action (where the
coadjoint orbit directions `𝔮` vanish), the covectors `a ∘ P` form the annihilator `𝔨^⊥`, and the
local cone `ν + 𝔨^⊥ + cone{-βⱼ ∘ R}` consists of the covectors `η` with `(η - ν)|_𝔨` in the cone
spanned by the negative weights `-βⱼ`: the local cone of Hilgert, Neeb and Plank. At a fixed
point, where `K = G` and `𝔨^⊥ = 0`, the model is the weight model `ν - ½ Σⱼ |zⱼ|² αⱼ` itself.

## Main results

* `TauCeti.CotangentBundle.localModelMap_smul_of_isMulCommutative`: for commutative `G`, the fibre
  map of the local model is `K`-equivariant.
* `TauCeti.CotangentBundle.localModelMap_eq_add_weightMomentMap`: the fibre map of a slice
  `V = ℂ^ι` with weights `βⱼ` is `ν + a ∘ P - ½ Σⱼ |zⱼ|² βⱼ ∘ R`.
* `TauCeti.CotangentBundle.balancedProductInducedMomentMap_mk_eq_add_weightMomentMap`: the
  momentum map of the model of a torus is `[g, a, z] ↦ ν + a ∘ P - ½ Σⱼ |zⱼ|² βⱼ ∘ R`.
* `TauCeti.CotangentBundle.map_balancedProductInducedMomentMap_nhds`: it maps the neighbourhood
  filter of `[g, a, z]` onto the neighbourhood filter of its value within the local cone
  `ν + {a ∘ P} + cone{-βⱼ ∘ R}`.
* `TauCeti.CotangentBundle.vadd_range_comp_add_range_weightMomentMap`: the local cone is
  `ν + 𝔨^⊥ + cone{-βⱼ ∘ R}`, the covectors `η` with `(η - ν)|_𝔨 ∈ cone{-βⱼ}`.
* `TauCeti.CotangentBundle.map_fixedPointModelMap_nhds`: at a fixed point the local cone is
  `ν + cone{-αⱼ}`.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Math. 94 (1994), 129–180, Lemmas 2.1–2.2 and Theorem 4.1.
-/

public section

noncomputable section

open Function Set Filter Topology MulAction
open scoped ContDiff Manifold Pointwise

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {K : Subgroup G} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F K]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
  {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪} {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}

/-! ### The fibre map of a commutative group -/

section Commutative

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G] [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)] {ωV : SymplecticForm V}

/-- **The fibre map of the local model of a commutative group is equivariant.** For commutative
`G` the adjoint actions of `G` and `K` are trivial, so `f(k • p) = Ad*_k (f p)` holds as soon as
`K` acts on `𝔪*` compatibly with `P`, `(k • a) ∘ P = a ∘ P`, and on `V` by linear
symplectomorphisms. This is the equivariance making `[g, p] ↦ Ad*_g (f p)` well defined on
`G ×_K (𝔪* × V)` (`TauCeti.CotangentBundle.balancedProductInducedMomentMap`). -/
theorem localModelMap_smul_of_isMulCommutative [IsMulCommutative G]
    (hPK : ∀ (k : K) (a : StrongDual ℝ 𝔪), (k • a).comp P = a.comp P)
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w) (k : K) (p : StrongDual ℝ 𝔪 × V) :
    localModelMap ωV ν P R (k • p) =
      localModelMap ωV ν P R p ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹ := by
  refine localModelMap_smul ωV ν P R (fun k ↦ ?_) (fun k a ↦ ?_) (fun k ξ ↦ ?_) hω k p <;>
    simp only [Lie.adjointContinuousLinearMap_eq_id, ContinuousLinearMap.id_apply]
  · exact ν.comp_id
  · exact (hPK k a).trans (a.comp P).comp_id.symm
  · -- `Ad_{k⁻¹}` is the identity of `𝔤 = T_1 G`, which is `E` by definition.
    exact congrArg R (ContinuousLinearMap.id_apply ξ)

end Commutative

/-! ### The local cone -/

section LocalCone

variable {ι : Type*}

/-- **The orbit and slice directions of the momentum are independent.** If `P` vanishes on the Lie
algebra `𝔨` of `K` and `R` restricts to the identity of `𝔨`, then the covectors `a ∘ P` meet the
span of the covectors `βⱼ ∘ R` trivially: a covector in that span is determined by its
restriction to `𝔨`, on which `a ∘ P` vanishes. -/
theorem disjoint_range_precomp_span_range_comp
    (hPι : ∀ κ : GroupLieAlgebra 𝓘(ℝ, F) K, P (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = 0)
    (hRι : ∀ κ : GroupLieAlgebra 𝓘(ℝ, F) K, R (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = κ)
    (β : ι → StrongDual ℝ F) :
    Disjoint
      (ContinuousLinearMap.precomp ℝ P : StrongDual ℝ 𝔪 →L[ℝ] StrongDual ℝ E).range
      (Submodule.span ℝ (range fun j ↦ (β j).comp R)) := by
  -- The projection `T = i ∘ R` of `𝔤` onto `𝔨`, read in `E`.
  set T : E →L[ℝ] E := (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).comp R
  -- A covector `η` in the span satisfies `η = η ∘ T`, since each `βⱼ ∘ R` does.
  have hspan (η : StrongDual ℝ E) (hη : η ∈ Submodule.span ℝ (range fun j ↦ (β j).comp R)) :
      η = η.comp T := by
    induction hη using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      ext ξ
      exact congrArg (β j) (hRι (R ξ)).symm
    | zero => exact (ContinuousLinearMap.zero_comp T).symm
    | add _ _ _ _ h₁ h₂ => rw [ContinuousLinearMap.add_comp, ← h₁, ← h₂]
    | smul c _ _ h => rw [ContinuousLinearMap.smul_comp, ← h]
  -- `P` vanishes on the image of `T`.
  have hPT : P.comp T = 0 := ContinuousLinearMap.ext fun ξ ↦ hPι (R ξ)
  rw [Submodule.disjoint_def]
  rintro η ⟨a, rfl⟩ hη
  rw [hspan _ hη, ContinuousLinearMap.coe_coe, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_assoc, hPT, ContinuousLinearMap.comp_zero]

variable [FiniteDimensional ℝ E] [Fintype ι] in
/-- **The local cone of a torus slice.** If `P` vanishes exactly on the Lie algebra `𝔨` of `K`, and
`R` restricts to the identity of `𝔨`, then the covectors `a ∘ P` form the annihilator `𝔨^⊥`, and
the local cone `ν + 𝔨^⊥ + cone{-βⱼ ∘ R}` consists of the covectors `η` whose restriction
`(η - ν)|_𝔨` lies in the cone `cone{-βⱼ}` spanned by the negative weights. This is the local cone
of Hilgert, Neeb and Plank. -/
theorem vadd_range_comp_add_range_weightMomentMap
    (hker : ∀ ξ, P ξ = 0 → ∃ κ, K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ = ξ)
    (hPι : ∀ κ : GroupLieAlgebra 𝓘(ℝ, F) K, P (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = 0)
    (hRι : ∀ κ : GroupLieAlgebra 𝓘(ℝ, F) K, R (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = κ)
    (β : ι → StrongDual ℝ F) :
    ν +ᵥ ((range fun a : StrongDual ℝ 𝔪 ↦ a.comp P) +
        range (weightMomentMap fun j ↦ (β j).comp R)) =
      {η | (η - ν).comp (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I) ∈
        range (weightMomentMap β)} := by
  -- `𝔨 = T_1 K` is `F` by definition; for the transpose of the inclusion `i : 𝔨 → 𝔤`, `i` is read
  -- as a map `F → E`, and `R` as a map `E → F`.
  set i := K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I
  -- The covectors `a ∘ P` are those vanishing on `𝔨`.
  have hA : (range fun a : StrongDual ℝ 𝔪 ↦ a.comp P) =
      ((ContinuousLinearMap.precomp ℝ (i : F →L[ℝ] E) : StrongDual ℝ E →L[ℝ] StrongDual ℝ F).ker :
        Set (StrongDual ℝ E)) := by
    ext η
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine ⟨?_, fun hη ↦ ?_⟩
    · rintro ⟨a, rfl⟩
      exact ContinuousLinearMap.ext fun κ ↦ (congrArg a (hPι κ)).trans (map_zero a)
    · -- `η` vanishes on `ker P ⊆ 𝔨`, so it is `a₀ ∘ P` for a covector `a₀` on the
      -- finite-dimensional range of `P`, which extends to `𝔪` by the Hahn–Banach theorem.
      set f := (P : E →ₗ[ℝ] 𝔪).rangeRestrict
      have hηf : (η : E →ₗ[ℝ] ℝ) ∈ (LinearMap.ker f).dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator, LinearMap.ker_rangeRestrict]
        intro ξ hξ
        obtain ⟨κ, hκ⟩ := hker ξ hξ
        exact (congrArg η hκ).symm.trans (DFunLike.congr_fun hη κ)
      rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hηf
      obtain ⟨a₀, ha₀⟩ := hηf
      obtain ⟨a, ha, -⟩ := exists_extension_norm_eq (LinearMap.range (P : E →ₗ[ℝ] 𝔪))
        (LinearMap.toContinuousLinearMap a₀)
      refine ⟨a, ContinuousLinearMap.ext fun ξ ↦ ?_⟩
      exact (ha (f ξ)).trans (LinearMap.congr_fun ha₀ ξ)
  have hri : LeftInverse (R : E →L[ℝ] F) (i : F →L[ℝ] E) := hRι
  ext η
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, hA]
  exact Set.ext_iff.1 (coe_ker_precomp_add_range_weightMomentMap (𝔥 := F) (𝔱 := E) hri β) (η - ν)

end LocalCone

/-! ### The fibre map of a torus slice -/

section Torus

variable [FiniteDimensional ℝ E] [CompleteSpace F] [LieGroup 𝓘(ℝ, F) ∞ K]
  {ι : Type*} [Fintype ι]
  [DistribMulAction K (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [SMulCommClass K ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞ K
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [T2Space K] {C : Type*} [FunLike C K Circle] {χ : ι → C} {β : ι → StrongDual ℝ F}

/-- **The fibre map of a torus slice.** If `K` acts on `ℂ^ι` through characters `χⱼ` with real
weights `βⱼ`, `χⱼ (exp κ) = e^{i βⱼ(κ)}`, then the fibre map of the local model is
`f(a, z) = ν + a ∘ P - ½ Σⱼ |zⱼ|² βⱼ ∘ R`: its slice term is the momentum map of the weight model
with the weights `βⱼ ∘ R`. -/
theorem localModelMap_eq_add_weightMomentMap
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun j ↦ Complex.arg (χ j k : ℂ)) z)
    (hβ : ∀ j (κ : GroupLieAlgebra 𝓘(ℝ, F) K),
      χ j (mulInvariantExp (I := 𝓘(ℝ, F)) κ) = Circle.exp (β j κ))
    (y : StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    localModelMap stdSymplecticForm ν P R y =
      ν + y.1.comp P + weightMomentMap (fun j ↦ (β j).comp R) y.2 := by
  ext ξ
  rw [localModelMap_apply, linearActionMomentMap_apply_eq_weightMomentMap_apply hχ hβ, add_apply,
    add_apply, ContinuousLinearMap.comp_apply]
  -- `GroupLieAlgebra 𝓘(ℝ, F) K` is `F` only up to unfolding, so the weights `βⱼ ∘ R` are
  -- compared through `exact` rather than `rw`.
  exact congrArg _ ((weightMomentMap_apply β y.2 (R ξ)).trans
    (weightMomentMap_apply (fun j ↦ (β j).comp R) y.2 ξ).symm)

/-- **The fibre map of a torus slice takes values in the local cone**
`ν + {a ∘ P} + cone{-βⱼ ∘ R}`. -/
theorem localModelMap_mem_vadd_add_range_weightMomentMap
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun j ↦ Complex.arg (χ j k : ℂ)) z)
    (hβ : ∀ j (κ : GroupLieAlgebra 𝓘(ℝ, F) K),
      χ j (mulInvariantExp (I := 𝓘(ℝ, F)) κ) = Circle.exp (β j κ))
    (y : StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    localModelMap stdSymplecticForm ν P R y ∈
      ν +ᵥ ((range fun a : StrongDual ℝ 𝔪 ↦ a.comp P) +
        range (weightMomentMap fun j ↦ (β j).comp R)) := by
  rw [localModelMap_eq_add_weightMomentMap hχ hβ, add_assoc]
  exact vadd_mem_vadd_set (add_mem_add (mem_range_self y.1) (mem_range_self y.2))

/-- **The fibre map of a torus slice is open onto its local cone.** Let `K` act on `ℂ^ι` through
characters `χⱼ` with real weights `βⱼ`, let `P` vanish on the Lie algebra `𝔨` of `K` and let `R`
restrict to the identity of `𝔨`. Then the fibre map `f(a, z) = ν + a ∘ P - ½ Σⱼ |zⱼ|² βⱼ ∘ R`
sends every neighbourhood of a point `y` onto a neighbourhood of `f(y)` within the local cone
`ν + {a ∘ P} + cone{-βⱼ ∘ R}`. -/
theorem image_localModelMap_mem_nhdsWithin
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun j ↦ Complex.arg (χ j k : ℂ)) z)
    (hβ : ∀ j (κ : GroupLieAlgebra 𝓘(ℝ, F) K),
      χ j (mulInvariantExp (I := 𝓘(ℝ, F)) κ) = Circle.exp (β j κ))
    (hPι : ∀ κ : GroupLieAlgebra 𝓘(ℝ, F) K, P (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = 0)
    (hRι : ∀ κ : GroupLieAlgebra 𝓘(ℝ, F) K, R (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = κ)
    (y : StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    {N : Set (StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))} (hN : N ∈ 𝓝 y) :
    localModelMap stdSymplecticForm ν P R '' N ∈
      𝓝[ν +ᵥ ((range fun a : StrongDual ℝ 𝔪 ↦ a.comp P) +
          range (weightMomentMap fun j ↦ (β j).comp R))]
        (localModelMap stdSymplecticForm ν P R y) := by
  set A := (ContinuousLinearMap.precomp ℝ P : StrongDual ℝ 𝔪 →L[ℝ] StrongDual ℝ E).range
  -- The fibre map factors through the map `Ψ(a, z) = (a ∘ P, z)` onto `A × ℂ^ι`, which is open
  -- since `A` is finite-dimensional.
  let Ψ : StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →
      A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    Prod.map ((ContinuousLinearMap.precomp ℝ P :
      StrongDual ℝ 𝔪 →L[ℝ] StrongDual ℝ E) : StrongDual ℝ 𝔪 →ₗ[ℝ] StrongDual ℝ E).rangeRestrict id
  have hΨ : IsOpenMap Ψ :=
    (LinearMap.isOpenMap_of_finiteDimensional (𝕜 := ℝ) (E := A) (F := StrongDual ℝ 𝔪) _
      (LinearMap.surjective_rangeRestrict _)).prodMap IsOpenMap.id
  have hf (x : StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
      localModelMap stdSymplecticForm ν P R x =
        ν + (((Ψ x).1 : StrongDual ℝ E) + weightMomentMap (fun j ↦ (β j).comp R) (Ψ x).2) := by
    rw [localModelMap_eq_add_weightMomentMap hχ hβ, add_assoc]
    simp [Ψ]
  -- The slice model `(a, z) ↦ ν + a + μ(z)` on `A × ℂ^ι` is open onto the local cone; it is read
  -- with the trivial parameter space `Unit`.
  have h := image_mem_nhdsWithin_vadd_add_range_weightMomentMap (P := Unit)
    (disjoint_range_precomp_span_range_comp hPι hRι β) ν ((), Ψ y)
    (N := Prod.snd ⁻¹' (Ψ '' N)) (continuous_snd.continuousAt.preimage_mem_nhds
      (hΨ.image_mem_nhds hN))
  rw [hf]
  refine mem_of_superset h ?_
  rintro _ ⟨w, ⟨x, hx, hxw⟩, rfl⟩
  exact ⟨x, hx, by rw [hf, hxw]⟩

/-- **The image germ of the fibre map of a torus slice.** Under the hypotheses of
`TauCeti.CotangentBundle.image_localModelMap_mem_nhdsWithin`, the fibre map maps the
neighbourhood filter of `y` onto the neighbourhood filter of `f(y)` within the local cone
`ν + {a ∘ P} + cone{-βⱼ ∘ R}`. -/
theorem map_localModelMap_nhds
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun j ↦ Complex.arg (χ j k : ℂ)) z)
    (hβ : ∀ j (κ : GroupLieAlgebra 𝓘(ℝ, F) K),
      χ j (mulInvariantExp (I := 𝓘(ℝ, F)) κ) = Circle.exp (β j κ))
    (hPι : ∀ κ : GroupLieAlgebra 𝓘(ℝ, F) K, P (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = 0)
    (hRι : ∀ κ : GroupLieAlgebra 𝓘(ℝ, F) K, R (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = κ)
    (y : StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    map (localModelMap stdSymplecticForm ν P R) (𝓝 y) =
      𝓝[ν +ᵥ ((range fun a : StrongDual ℝ 𝔪 ↦ a.comp P) +
          range (weightMomentMap fun j ↦ (β j).comp R))]
        (localModelMap stdSymplecticForm ν P R y) :=
  le_antisymm
    (tendsto_nhdsWithin_iff.2 ⟨(contDiff_localModelMap _ ν P R).continuous.tendsto y,
      Eventually.of_forall (localModelMap_mem_vadd_add_range_weightMomentMap hχ hβ)⟩)
    (le_map fun _ hN ↦ image_localModelMap_mem_nhdsWithin hχ hβ hPι hRι y hN)

/-! ### The momentum map of the local model of a torus -/

section BalancedProduct

variable [LieGroup I ∞ G] [IsMulCommutative G] [DistribMulAction K (StrongDual ℝ 𝔪)]
  {hfK : ∀ (k : K) (y : StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)),
    localModelMap stdSymplecticForm ν P R (k • y) =
      localModelMap stdSymplecticForm ν P R y ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}

/-- **The momentum map of the local model of a torus.** For commutative `G` and `K` acting on the
slice `ℂ^ι` through characters `χⱼ` with real weights `βⱼ`, the momentum map of
`Y = G ×_K (𝔪* × ℂ^ι)` is `[g, a, z] ↦ ν + a ∘ P - ½ Σⱼ |zⱼ|² βⱼ ∘ R`, constant along the
orbits. -/
theorem balancedProductInducedMomentMap_mk_eq_add_weightMomentMap
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun j ↦ Complex.arg (χ j k : ℂ)) z)
    (hβ : ∀ j (κ : GroupLieAlgebra 𝓘(ℝ, F) K),
      χ j (mulInvariantExp (I := 𝓘(ℝ, F)) κ) = Circle.exp (β j κ))
    (g : G) (y : StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    balancedProductInducedMomentMap G hfK (BalancedProduct.mk K (K.toRightTranslation g) y) =
      ((ν + y.1.comp P + weightMomentMap (fun j ↦ (β j).comp R) y.2 : StrongDual ℝ E) :
        E →ₗ[ℝ] ℝ) := by
  rw [balancedProductInducedMomentMap_mk_of_isMulCommutative,
    localModelMap_eq_add_weightMomentMap hχ hβ]

/-- **The image germ of the momentum map of the local model of a torus.** Let `G` be commutative,
let `K` act on the slice `ℂ^ι` through characters `χⱼ` with real weights `βⱼ`, let `P` vanish on
the Lie algebra `𝔨` of `K` and let `R` restrict to the identity of `𝔨`. Then the momentum map of
`Y = G ×_K (𝔪* × ℂ^ι)`, read in the continuous dual `𝔤*`, maps the neighbourhood filter of
`[g, y]` onto the neighbourhood filter of its value `f(y)` within the local cone
`ν + {a ∘ P} + cone{-βⱼ ∘ R}`. When `P` vanishes exactly on `𝔨`, this cone is
`ν + 𝔨^⊥ + cone{-βⱼ ∘ R}` (`TauCeti.CotangentBundle.vadd_range_comp_add_range_weightMomentMap`). -/
theorem map_balancedProductInducedMomentMap_nhds
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun j ↦ Complex.arg (χ j k : ℂ)) z)
    (hβ : ∀ j (κ : GroupLieAlgebra 𝓘(ℝ, F) K),
      χ j (mulInvariantExp (I := 𝓘(ℝ, F)) κ) = Circle.exp (β j κ))
    (hPι : ∀ κ : GroupLieAlgebra 𝓘(ℝ, F) K, P (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = 0)
    (hRι : ∀ κ : GroupLieAlgebra 𝓘(ℝ, F) K, R (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ) = κ)
    (g : G) (y : StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    map (fun x ↦ (LinearMap.toContinuousLinearMap (balancedProductInducedMomentMap G hfK x) :
        StrongDual ℝ E)) (𝓝 (BalancedProduct.mk K (K.toRightTranslation g) y)) =
      𝓝[ν +ᵥ ((range fun a : StrongDual ℝ 𝔪 ↦ a.comp P) +
          range (weightMomentMap fun j ↦ (β j).comp R))]
        (localModelMap stdSymplecticForm ν P R y) := by
  set μ := fun x ↦ (LinearMap.toContinuousLinearMap (balancedProductInducedMomentMap G hfK x) :
    StrongDual ℝ E)
  -- On a class `[h, z]`, `μ` is the fibre map at `z`.
  have hμ (h : G) (z : StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
      μ (BalancedProduct.mk K (K.toRightTranslation h) z) =
        localModelMap stdSymplecticForm ν P R z := by
    simp only [μ]
    rw [balancedProductInducedMomentMap_mk_of_isMulCommutative]
    ext ξ
    rw [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_coe]
  -- `μ` is continuous, as on representatives it is the fibre map of the second coordinate.
  have hc : Continuous μ := by
    refine isQuotientMap_quotient_mk'.continuous_iff.2 ?_
    have h (x : K.RightTranslation × (StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))) :
        μ (Quotient.mk _ x) = localModelMap stdSymplecticForm ν P R x.2 := by
      rw [BalancedProduct.quotientMk_eq_mk_toRightTranslation, hμ]
    have hf : Continuous fun x : K.RightTranslation ×
        (StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ↦
        localModelMap stdSymplecticForm ν P R x.2 :=
      (contDiff_localModelMap _ ν P R).continuous.comp continuous_snd
    exact hf.congr fun x ↦ (h x).symm
  rw [← hμ g y]
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨hc.tendsto _, Eventually.of_forall fun x ↦ ?_⟩)
    (le_map fun N hN ↦ ?_)
  · induction x using BalancedProduct.induction_on_toRightTranslation with
    | h h z =>
      rw [hμ]
      exact localModelMap_mem_vadd_add_range_weightMomentMap hχ hβ z
  · -- The `z` with `[g, z] ∈ N` form a neighbourhood of `y`, which the fibre map sends onto a
    -- neighbourhood of `f(y)` in the local cone.
    have hN' : {z | BalancedProduct.mk K (K.toRightTranslation g) z ∈ N} ∈ 𝓝 y :=
      (continuous_quotient_mk'.comp (Continuous.prodMk_right _)).continuousAt.preimage_mem_nhds hN
    rw [hμ]
    refine mem_of_superset (image_localModelMap_mem_nhdsWithin hχ hβ hPι hRι y hN') ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hz, hμ g z⟩

end BalancedProduct

end Torus

/-! ### The model at a fixed point -/

section FixedPoint

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
  {ι : Type*} [Fintype ι]
  [DistribMulAction G (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [SMulCommClass G ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [ContMDiffSMul I 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞ G
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  {C : Type*} [FunLike C G Circle] {χ : ι → C} {α : ι → StrongDual ℝ E}

/-- **The model at a fixed point is the weight model.** If `G` acts on `ℂ^ι` through characters
`χⱼ` with real weights `αⱼ`, then the fibre map `z ↦ ν + μ_V(z)` of the model `G ×_G ℂ^ι` at a
fixed point is `ν - ½ Σⱼ |zⱼ|² αⱼ`. -/
theorem fixedPointModelMap_eq_add_weightMomentMap
    (hχ : ∀ (g : G) z, g • z = weightRotation (fun j ↦ Complex.arg (χ j g : ℂ)) z)
    (hα : ∀ j (ξ : GroupLieAlgebra I G), χ j (mulInvariantExp (I := I) ξ) = Circle.exp (α j ξ))
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    fixedPointModelMap I G stdSymplecticForm ν z = ν + weightMomentMap α z := by
  ext ξ
  rw [fixedPointModelMap_apply, add_apply]
  exact congrArg (ν ξ + ·) (linearActionMomentMap_apply_eq_weightMomentMap_apply hχ hα z ξ)

/-- **The image germ at a fixed point.** If `G` acts on `ℂ^ι` through characters `χⱼ` with real
weights `αⱼ`, then the fibre map of the model at a fixed point maps the neighbourhood filter of `z`
onto the neighbourhood filter of its value within `ν + cone{-αⱼ}`: here `K = G` and `𝔨^⊥ = 0`. -/
theorem map_fixedPointModelMap_nhds
    (hχ : ∀ (g : G) z, g • z = weightRotation (fun j ↦ Complex.arg (χ j g : ℂ)) z)
    (hα : ∀ j (ξ : GroupLieAlgebra I G), χ j (mulInvariantExp (I := I) ξ) = Circle.exp (α j ξ))
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    map (fixedPointModelMap I G stdSymplecticForm ν) (𝓝 z) =
      𝓝[ν +ᵥ range (weightMomentMap α)] (fixedPointModelMap I G stdSymplecticForm ν z) := by
  have h : fixedPointModelMap I G stdSymplecticForm ν = (ν + ·) ∘ weightMomentMap α :=
    funext (fixedPointModelMap_eq_add_weightMomentMap hχ hα)
  rw [h, ← map_map, comp_apply]
  -- The weight model maps `𝓝 z` onto `𝓝[range μ] μ(z)`, and translation by `ν` is an embedding.
  have hw : map (weightMomentMap α) (𝓝 z) = 𝓝[range (weightMomentMap α)] (weightMomentMap α z) :=
    le_antisymm (tendsto_nhdsWithin_iff.2 ⟨(continuous_weightMomentMap α).tendsto z,
      Eventually.of_forall mem_range_self⟩)
      (le_map fun _ hN ↦ image_mem_nhdsWithin_range_weightMomentMap α z hN)
  rw [hw, ← Homeomorph.coe_addLeft, (Homeomorph.addLeft ν).isEmbedding.map_nhdsWithin_eq,
    Homeomorph.coe_addLeft, ← image_vadd]
  simp only [vadd_eq_add]

end FixedPoint

end TauCeti.CotangentBundle
