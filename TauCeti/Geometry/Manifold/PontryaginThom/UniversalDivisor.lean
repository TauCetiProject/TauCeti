/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.DivisorLine

/-!
# The divisor line of a family of framed tubes

Let `τ i : S i × ℂ → B` be finitely many framed tubes with pairwise disjoint images and compact
cores `Cᵢ`, and `𝒪(D)` the line bundle of the cycle `D = Σ mᵢ Cᵢ`
(`TauCeti.tubeDivisorCore`). Its first Chern class is the weighted sum of the Thom classes of the
tubes (`TauCeti.lineFirstChernClass_tubeDivisorCore`). This file proves that this class is natural
under maps pulling tubes back to tubes, and applies this to families of cycles over a parameter
space, as in the universal divisor line of Taubes's comparison of Seiberg–Witten and Gromov
invariants.

**Naturality.** Let `g : B' → B` carry framed tubes `τ' i` of `B'` to the tubes `τ i` fibre by
fibre, `g (τ' i (x, v)) = τ i (φ i x, v)`, and pull the image of `τ i` back into that of `τ' i`.
Then the Pontryagin–Thom collapses of the tubes are natural
(`TauCeti.pontryaginThomCollapse_comp_of_apply_eq`), and so is the class of the divisor line:
`g^* c₁(𝒪(D)) = c₁(𝒪(D'))` for the cycle `D'` of the cores of the `τ' i` with the same weights
(`TauCeti.singularCohomologyMap_lineFirstChernClass_tubeDivisorCore`).

**Families.** Let `P` be a parameter space and `T i : (S i × P) × ℂ → X × P` framed tubes of
`X × P` over `P`, that is, preserving the parameter: `(T i ((x, p), v)).2 = p`. They describe a
family of cycles `D_p = Σ mᵢ Cᵢ(p)` of `X`, parametrized by `p ∈ P`, and the line `𝒪(D)` of the
cores of the `T i` is the universal divisor line over `X × P`, whose class is pinned by the Thom
classes of the universal cycle, not only by its fibres.

* At each parameter `p`, the slices `tubeSlice (T i) p : (x, v) ↦ (T i ((x, p), v)).1` are framed
  tubes of `X` around the cores of `D_p` (`TauCeti.IsFramedTube.tubeSlice`), and the restriction
  of the universal divisor line to `X × {p}` has the class of the line of `D_p` when `P` is
  compact and Hausdorff:
  `c₁(𝒪(D))|_(X × {p}) = c₁(𝒪(D_p))`
  (`TauCeti.singularCohomologyMap_prodMk_lineFirstChernClass_tubeDivisorCore`).
* Consequently the class `c₁(𝒪(D_p))` is the same for all parameters in one path component of `P`
  (`TauCeti.lineFirstChernClass_tubeDivisorCore_tubeSlice_eq_of_joined`), with no compactness of
  `P`: pulled back along a path, the family lives over the compact interval. A continuously moving
  cycle keeps the class of its line.
* Along a continuous map `r : P' → P` of compact parameter spaces, such as the inclusion of a
  refinement, the family pulls back to the framed tubes `tubeBaseChange (T i) r` of `X × P'`
  (`TauCeti.IsFramedTube.tubeBaseChange`), whose universal divisor line has the class pulled back
  along `X × P' → X × P`
  (`TauCeti.singularCohomologyMap_prodMap_lineFirstChernClass_tubeDivisorCore`).

## Main definitions

* `TauCeti.tubeSlice`: the slice of a tube of `X × P` at a parameter.
* `TauCeti.tubeBaseChange`: the pullback of a tube of `X × P` along a map of parameter spaces.

## Main results

* `TauCeti.singularCohomologyMap_lineFirstChernClass_tubeDivisorCore`: `g^* c₁(𝒪(D)) = c₁(𝒪(D'))`.
* `TauCeti.singularCohomologyMap_prodMk_lineFirstChernClass_tubeDivisorCore`: the universal divisor
  line restricts on `X × {p}` to the class of the line of `D_p`.
* `TauCeti.lineFirstChernClass_tubeDivisorCore_tubeSlice_eq_of_joined`: the class of the line of
  `D_p` is constant along paths in `P`.
* `TauCeti.singularCohomologyMap_prodMap_lineFirstChernClass_tubeDivisorCore`: the universal divisor
  line is compatible with pullback of parameters.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609 (the universal divisor line over the configuration spaces).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §6 and §12 (the Thom class of a tube and the Poincaré dual of a zero set).
-/

public section

noncomputable section

open CategoryTheory Function Module Set Topology

namespace TauCeti

/-! ### Naturality of the divisor line -/

section Naturality

variable {B B' : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace B'] [T2Space B']
  {ι : Type*} [Finite ι] {S S' : ι → Type} [∀ i, TopologicalSpace (S i)]
  [∀ i, CompactSpace (S i)] [∀ i, TopologicalSpace (S' i)] [∀ i, CompactSpace (S' i)]
  {f : ∀ i, S i → B} {τ : ∀ i, S i × ℂ → B} {f' : ∀ i, S' i → B'} {τ' : ∀ i, S' i × ℂ → B'}

/-- **Naturality of the divisor line.** Let `g : B' → B` carry the framed tubes `τ' i` of `B'` to
the framed tubes `τ i` of `B` fibre by fibre, `g (τ' i (x, v)) = τ i (φ i x, v)`, and pull the
image of each `τ i` back into that of `τ' i`. Then `g` pulls the class of the line `𝒪(Σ mᵢ Cᵢ)` of
the cores of the `τ i` back to the class of the line `𝒪(Σ mᵢ C'ᵢ)` of the cores of the `τ' i`. -/
theorem singularCohomologyMap_lineFirstChernClass_tubeDivisorCore
    (h : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
    (hZ : IsClosed (⋃ i, range (f i))) (h' : ∀ i, IsFramedTube (f' i) (τ' i))
    (hd' : Pairwise (Disjoint on fun i ↦ range (τ' i))) (hZ' : IsClosed (⋃ i, range (f' i)))
    (m : ι → ℕ) (g : C(B', B)) {φ : ∀ i, S' i → S i}
    (hg : ∀ i x v, g (τ' i (x, v)) = τ i (φ i x, v))
    (hpre : ∀ i, g ⁻¹' range (τ i) ⊆ range (τ' i)) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) 2
        (lineFirstChernClass ℂ (tubeDivisorCore h hd hZ m).Fiber (finrank_self ℂ)) =
      lineFirstChernClass ℂ (tubeDivisorCore h' hd' hZ' m).Fiber (finrank_self ℂ) := by
  have := Fintype.ofFinite ι
  -- A class `θ` restricting to the generator exists by excision onto the finite part of `ℂ⁺`.
  have := isIso_singularCohomologyMap_onePointThomPairIncl
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (N := ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ 2
  obtain ⟨θ, hθ⟩ := (ConcreteCategory.bijective_of_isIso
    (TopPair.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (onePointThomPairIncl ℂ) 2)).2
    (Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
  rw [lineFirstChernClass_tubeDivisorCore h hd hZ m θ hθ,
    lineFirstChernClass_tubeDivisorCore h' hd' hZ' m θ hθ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- The collapse of `τ i` after `g` is the collapse of `τ' i`.
  have hc : (pontryaginThomCollapseMap (h i).isOpenEmbedding).comp g =
      pontryaginThomCollapseMap (h' i).isOpenEmbedding :=
    ContinuousMap.coe_injective <| by
      rw [ContinuousMap.coe_comp, coe_pontryaginThomCollapseMap, coe_pontryaginThomCollapseMap]
      exact pontryaginThomCollapse_comp_of_apply_eq (h i).isOpenEmbedding.injective
        (h' i).isOpenEmbedding.injective (hg i) (hpre i)
  rw [map_nsmul, ← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp,
    hc]

end Naturality

/-! ### Slices of a family of tubes -/

section Slice

variable {X P S V : Type*}

/-- The **slice** at the parameter `p` of a tube `T : (S × P) × V → X × P` of a product:
the map `(x, v) ↦ (T ((x, p), v)).1`. For a tube preserving the parameter it is a tube of `X`
(`TauCeti.IsFramedTube.tubeSlice`). -/
def tubeSlice (T : (S × P) × V → X × P) (p : P) : S × V → X :=
  fun q ↦ (T ((q.1, p), q.2)).1

@[simp]
theorem tubeSlice_apply (T : (S × P) × V → X × P) (p : P) (x : S) (v : V) :
    tubeSlice T p (x, v) = (T ((x, p), v)).1 :=
  (rfl)

variable {T : (S × P) × V → X × P}

/-- For a tube preserving the parameter, the point `(x, p)` lies in its image exactly when `x`
lies in the image of its slice at `p`. -/
theorem range_tubeSlice (hT : ∀ q, (T q).2 = q.1.2) (p : P) :
    range (tubeSlice T p) = (fun x ↦ (x, p)) ⁻¹' range T := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨((q.1, p), q.2), Prod.ext rfl (hT _)⟩
  · rintro ⟨⟨⟨y, p'⟩, v⟩, hq⟩
    obtain rfl : p' = p := (hT _).symm.trans (congrArg Prod.snd hq)
    exact ⟨(y, v), congrArg Prod.fst hq⟩

/-- The slices at `p` of tubes preserving the parameter with pairwise disjoint images have
pairwise disjoint images. -/
theorem pairwise_disjoint_range_tubeSlice {ι : Type*} {S : ι → Type*}
    {T : ∀ i, (S i × P) × V → X × P} (hT : ∀ i q, (T i q).2 = q.1.2)
    (hd : Pairwise (Disjoint on fun i ↦ range (T i))) (p : P) :
    Pairwise (Disjoint on fun i ↦ range (tubeSlice (T i) p)) := fun i j hij ↦ by
  simp only [onFun, range_tubeSlice (hT _)]
  exact (hd hij).preimage _

variable [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace S] [TopologicalSpace V]

/-- **The slice of a framed tube over `P` is a framed tube.** If a framed tube `T` of `X × P`
around `F` preserves the parameter, then its slice at `p` is a framed tube of `X` around
`x ↦ (F (x, p)).1`. -/
theorem IsFramedTube.tubeSlice [Zero V] {F : S × P → X × P} (h : IsFramedTube F T)
    (hT : ∀ q, (T q).2 = q.1.2) (p : P) :
    IsFramedTube (fun x ↦ (F (x, p)).1) (tubeSlice T p) where
  isOpenEmbedding := by
    -- The tube read on the slice `X × {p}` is an embedding with values in that slice.
    have he : IsEmbedding (T ∘ Prod.map (fun x : S ↦ (x, p)) id) :=
      h.isOpenEmbedding.isEmbedding.comp ((isEmbedding_prodMkLeft p).prodMap .id)
    have hcomp : (fun x ↦ (x, p)) ∘ TauCeti.tubeSlice T p = T ∘ Prod.map (fun x ↦ (x, p)) id :=
      funext fun q ↦ Prod.ext rfl (hT ((q.1, p), q.2)).symm
    refine ⟨⟨IsInducing.of_comp (continuous_fst.comp he.continuous)
      (continuous_id.prodMk continuous_const) (hcomp ▸ he.isInducing), fun q q' hqq' ↦
        he.injective (by rw [← hcomp, comp_apply, comp_apply, hqq'])⟩, ?_⟩
    rw [range_tubeSlice hT]
    exact h.isOpenEmbedding.isOpen_range.preimage (continuous_id.prodMk continuous_const)
  apply_zero x := by rw [tubeSlice_apply, h.apply_zero]

end Slice

/-! ### Pullback of a family of tubes along a map of parameters -/

section BaseChange

variable {X P P' S V : Type*}

/-- The **pullback** of a tube `T : (S × P) × V → X × P` of a product along a map `r : P' → P` of
parameters: the tube `((x, p'), v) ↦ ((T ((x, r p'), v)).1, p')` of `X × P'`. For a tube preserving
the parameter it is a tube of `X × P'` (`TauCeti.IsFramedTube.tubeBaseChange`). -/
def tubeBaseChange (T : (S × P) × V → X × P) (r : P' → P) : (S × P') × V → X × P' :=
  fun q ↦ ((T ((q.1.1, r q.1.2), q.2)).1, q.1.2)

@[simp]
theorem tubeBaseChange_apply (T : (S × P) × V → X × P) (r : P' → P) (x : S) (p' : P') (v : V) :
    tubeBaseChange T r ((x, p'), v) = ((T ((x, r p'), v)).1, p') :=
  (rfl)

variable {T : (S × P) × V → X × P} {r : P' → P}

/-- The pullback of a tube along a map of parameters preserves the parameter. -/
@[simp]
theorem snd_tubeBaseChange (q : (S × P') × V) : (tubeBaseChange T r q).2 = q.1.2 :=
  (rfl)

/-- The map `X × P' → X × P` induced by `r` carries the pullback of a tube preserving the parameter
to the tube. -/
theorem prodMap_tubeBaseChange (hT : ∀ q, (T q).2 = q.1.2) (q : (S × P') × V) :
    Prod.map id r (tubeBaseChange T r q) = T ((q.1.1, r q.1.2), q.2) :=
  Prod.ext rfl (hT ((q.1.1, r q.1.2), q.2)).symm

/-- The image of the pullback of a tube preserving the parameter is the preimage of the image of
the tube under `X × P' → X × P`. -/
theorem range_tubeBaseChange (hT : ∀ q, (T q).2 = q.1.2) :
    range (tubeBaseChange T r) = Prod.map id r ⁻¹' range T := by
  ext ⟨x, p'⟩
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨((q.1.1, r q.1.2), q.2), by rw [← hq, prodMap_tubeBaseChange hT]⟩
  · rintro ⟨⟨⟨y, p⟩, v⟩, hq⟩
    obtain rfl : p = r p' := (hT _).symm.trans (congrArg Prod.snd hq)
    have hx := congrArg Prod.fst hq
    exact ⟨((y, p'), v), Prod.ext hx rfl⟩

/-- The pullbacks of tubes preserving the parameter with pairwise disjoint images have pairwise
disjoint images. -/
theorem pairwise_disjoint_range_tubeBaseChange {ι : Type*} {S : ι → Type*}
    {T : ∀ i, (S i × P) × V → X × P} (hT : ∀ i q, (T i q).2 = q.1.2)
    (hd : Pairwise (Disjoint on fun i ↦ range (T i))) (r : P' → P) :
    Pairwise (Disjoint on fun i ↦ range (tubeBaseChange (T i) r)) := fun i j hij ↦ by
  simp only [onFun, range_tubeBaseChange (hT _)]
  exact (hd hij).preimage _

variable [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace S]
  [TopologicalSpace V]

/-- **The pullback of a framed tube over `P` is a framed tube over `P'`.** If a framed tube `T` of
`X × P` around `F` preserves the parameter, then for a continuous `r : P' → P` its pullback is a
framed tube of `X × P'` around `(x, p') ↦ ((F (x, r p')).1, p')`. -/
theorem IsFramedTube.tubeBaseChange [Zero V] {F : S × P → X × P} (h : IsFramedTube F T)
    (hT : ∀ q, (T q).2 = q.1.2) (hr : Continuous r) :
    IsFramedTube (fun y ↦ ((F (y.1, r y.2)).1, y.2)) (TauCeti.tubeBaseChange T r) where
  isOpenEmbedding := by
    -- Remembering the parameter of `P'` next to the point `(x, r p')` of `X × P` is an embedding,
    -- through which the pullback reads as `T` itself.
    let G : X × P' → (X × P) × P' := fun y ↦ ((y.1, r y.2), y.2)
    let Ψ : (S × P') × V → ((S × P) × V) × P' := fun q ↦ (((q.1.1, r q.1.2), q.2), q.1.2)
    have hΨ : IsEmbedding Ψ := IsEmbedding.of_leftInverse
      (f := fun z : ((S × P) × V) × P' ↦ ((z.1.1.1, z.2), z.1.2)) (fun _ ↦ rfl) (by fun_prop)
      (by fun_prop)
    have he : IsEmbedding (Prod.map T id ∘ Ψ) :=
      (h.isOpenEmbedding.isEmbedding.prodMap .id).comp hΨ
    have hcomp : G ∘ TauCeti.tubeBaseChange T r = Prod.map T id ∘ Ψ :=
      funext fun q ↦ Prod.ext (prodMap_tubeBaseChange hT q) rfl
    have hG : Continuous G := by fun_prop
    have hTc : Continuous T := h.isOpenEmbedding.continuous
    have hc : Continuous (TauCeti.tubeBaseChange T r) := by
      unfold TauCeti.tubeBaseChange
      fun_prop
    refine ⟨⟨IsInducing.of_comp hc hG (hcomp ▸ he.isInducing), fun q q' hqq' ↦
        he.injective (by rw [← hcomp, comp_apply, comp_apply, hqq'])⟩, ?_⟩
    rw [range_tubeBaseChange hT]
    exact h.isOpenEmbedding.isOpen_range.preimage (continuous_id.prodMap hr)
  apply_zero y := by rw [tubeBaseChange_apply, h.apply_zero]

end BaseChange

/-! ### The universal divisor line of a family -/

section Family

variable {X P P' : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace P] {ι : Type*}
  [Finite ι] {S : ι → Type} [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
  {F : ∀ i, S i × P → X × P} {T : ∀ i, (S i × P) × ℂ → X × P}
  (h : ∀ i, IsFramedTube (F i) (T i)) (hT : ∀ i q, (T i q).2 = q.1.2)
  (hd : Pairwise (Disjoint on fun i ↦ range (T i))) (hZ : IsClosed (⋃ i, range (F i)))
  (m : ι → ℕ)

/-- **The universal divisor line restricts on fibres to the divisor lines of the slices.** Let
`T i` be framed tubes of `X × P` preserving the parameter, with pairwise disjoint images, and
`𝒪(D)` the line of their cores, weighted by `m i`. At each parameter `p`, the restriction of
`c₁(𝒪(D))` to `X × {p}` is the class of the line `𝒪(D_p)` of the cores of the slices of the
`T i` at `p`, with the same weights. -/
theorem singularCohomologyMap_prodMk_lineFirstChernClass_tubeDivisorCore [T2Space P]
    [CompactSpace P] (p : P) (hdp : Pairwise (Disjoint on fun i ↦ range (tubeSlice (T i) p)))
    (hZp : IsClosed (⋃ i, range fun x ↦ (F i (x, p)).1)) :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨fun x : X ↦ (x, p), by fun_prop⟩) 2
        (lineFirstChernClass ℂ (tubeDivisorCore h hd hZ m).Fiber (finrank_self ℂ)) =
      lineFirstChernClass ℂ
        (tubeDivisorCore (fun i ↦ (h i).tubeSlice (hT i) p) hdp hZp m).Fiber (finrank_self ℂ) :=
  singularCohomologyMap_lineFirstChernClass_tubeDivisorCore h hd hZ
    (fun i ↦ (h i).tubeSlice (hT i) p) hdp hZp m _ (φ := fun _ x ↦ (x, p))
    (fun i x v ↦ Prod.ext rfl (hT i ((x, p), v)).symm) fun i ↦ (range_tubeSlice (hT i) p).superset

include hd in
/-- **The class of the divisor line is constant along paths of parameters.** For framed tubes
`T i` of `X × P` preserving the parameter, with pairwise disjoint images, the lines of the cycles
`D_p` and `D_q` of the slices at two parameters joined by a path have the same first Chern
class. -/
theorem lineFirstChernClass_tubeDivisorCore_tubeSlice_eq_of_joined {p q : P} (hpq : Joined p q)
    (hdp : Pairwise (Disjoint on fun i ↦ range (tubeSlice (T i) p)))
    (hZp : IsClosed (⋃ i, range fun x ↦ (F i (x, p)).1))
    (hdq : Pairwise (Disjoint on fun i ↦ range (tubeSlice (T i) q)))
    (hZq : IsClosed (⋃ i, range fun x ↦ (F i (x, q)).1)) :
    lineFirstChernClass ℂ
        (tubeDivisorCore (fun i ↦ (h i).tubeSlice (hT i) p) hdp hZp m).Fiber (finrank_self ℂ) =
      lineFirstChernClass ℂ
        (tubeDivisorCore (fun i ↦ (h i).tubeSlice (hT i) q) hdq hZq m).Fiber (finrank_self ℂ) := by
  -- Pull the family back along a path from `p` to `q`, to a family over the compact interval.
  let γ := hpq.somePath
  have h' := fun i ↦ (h i).tubeBaseChange (hT i) γ.continuous
  have hd' := pairwise_disjoint_range_tubeBaseChange hT hd γ
  have hZ' : IsClosed (⋃ i, range fun y : S i × unitInterval ↦ ((F i (y.1, γ y.2)).1, y.2)) :=
    isClosed_iUnion_of_finite fun i ↦ (h' i).isClosed_range
  -- The slices at the ends of the path are the restrictions of the pulled-back family.
  have hend (t : unitInterval) (p : P) (ht : γ t = p)
      (hdp : Pairwise (Disjoint on fun i ↦ range (tubeSlice (T i) p)))
      (hZp : IsClosed (⋃ i, range fun x ↦ (F i (x, p)).1)) :
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨fun x : X ↦ (x, t), by fun_prop⟩) 2
          (lineFirstChernClass ℂ (tubeDivisorCore h' hd' hZ' m).Fiber (finrank_self ℂ)) =
        lineFirstChernClass ℂ
          (tubeDivisorCore (fun i ↦ (h i).tubeSlice (hT i) p) hdp hZp m).Fiber
          (finrank_self ℂ) :=
    singularCohomologyMap_lineFirstChernClass_tubeDivisorCore h' hd' hZ'
      (fun i ↦ (h i).tubeSlice (hT i) p) hdp hZp m _ (φ := fun _ x ↦ (x, t))
      (fun i x v ↦ by simp [ht]) fun i x hx ↦ by
        rw [range_tubeBaseChange (hT i)] at hx
        rw [range_tubeSlice (hT i)]
        simpa [ht] using hx
  rw [← hend 0 p γ.source hdp hZp, ← hend 1 q γ.target hdq hZq]
  -- The inclusions of `X × {0}` and `X × {1}` are homotopic.
  let H : TopCat.Homotopy
      (TopCat.ofHom (⟨fun x : X ↦ (x, 0), by fun_prop⟩ : C(X, X × unitInterval)))
      (TopCat.ofHom ⟨fun x ↦ (x, 1), by fun_prop⟩) :=
    { toFun := fun z ↦ (z.2, z.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp }
  rw [TopCat.Homotopy.congr_singularCohomologyMap H]

/-- **The universal divisor line is compatible with pullback of parameters.** Let `T i` be framed
tubes of `X × P` preserving the parameter, with pairwise disjoint images, and `r : P' → P` a
continuous map of compact parameter spaces. Then `X × P' → X × P` pulls the class of the line of
the cores of the `T i` back to the class of the line of the cores of their pullbacks along `r`,
with the same weights. -/
theorem singularCohomologyMap_prodMap_lineFirstChernClass_tubeDivisorCore [T2Space P]
    [CompactSpace P] [TopologicalSpace P'] [T2Space P'] [CompactSpace P'] (r : C(P', P))
    (hd' : Pairwise (Disjoint on fun i ↦ range (tubeBaseChange (T i) r)))
    (hZ' : IsClosed (⋃ i, range fun y : S i × P' ↦ ((F i (y.1, r y.2)).1, y.2))) :
    TopCat.singularCohomologyMap (TopCat.ofHom ((ContinuousMap.id X).prodMap r)) 2
        (lineFirstChernClass ℂ (tubeDivisorCore h hd hZ m).Fiber (finrank_self ℂ)) =
      lineFirstChernClass ℂ
        (tubeDivisorCore (fun i ↦ (h i).tubeBaseChange (hT i) r.continuous) hd' hZ' m).Fiber
        (finrank_self ℂ) :=
  singularCohomologyMap_lineFirstChernClass_tubeDivisorCore h hd hZ
    (fun i ↦ (h i).tubeBaseChange (hT i) r.continuous) hd' hZ' m _
    (φ := fun _ y ↦ (y.1, r y.2)) (fun i x v ↦ prodMap_tubeBaseChange (hT i) (x, v))
    fun i ↦ (range_tubeBaseChange (hT i)).superset

end Family

end TauCeti
