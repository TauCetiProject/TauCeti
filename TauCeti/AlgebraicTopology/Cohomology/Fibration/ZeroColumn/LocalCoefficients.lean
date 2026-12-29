/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.ZeroColumn.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Zero
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression
public import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# The column `s = 0` of the cohomological Serre spectral sequence with local coefficients

Let `p : E ⟶ B` be a Serre fibration and `M` a module over a ring `R`. The fibre cohomology
`b ↦ Hq(p⁻¹(b); M)` is a local coefficient system on `B` with path-transport monodromy
(`TauCeti.TopCat.serreFiberCohomologyLocalSystem`); write `Hq(F; M)` for it. When `B` is a CW
complex, this file identifies the column `s = 0` of the second page of the cohomological Serre
spectral sequence of `p` with the zeroth cohomology of `B` with values in this system,

`E₂^{0,q} ≅ H⁰(B; Hq(F; M))`

(`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology`): a class is read
through its values on the fibres over the points of the `0`-skeleton
(`TauCeti.TopCat.homologyπ_comp_serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_hom`).
This is the column `s = 0` of the classical identification `E₂^{s,q} ≅ H^s(B; Hq(F; M))`, and the
cohomological counterpart of
`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoTwistedHomology`.

The column `s = 0` of the second page is the kernel of the transport differences along the
`1`-cells (`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXZeroIsoKernel`): the classes
of `Hq(p⁻¹(X⁰); M)` whose restrictions to the fibres over the two end points of every `1`-cell are
carried to one another by transport along it. The zeroth cohomology is the module of flat
sections of the system (`TauCeti.LocalCoefficientSystem.isLimitCohomology₀Cone`): families of
fibre classes over all the points of `B`, carried to one another by transport along every path.
The comparison has three steps.

* The restrictions to the fibres over the centres of the `0`-cells exhibit
  `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)` as the product of the cohomology of these fibres
  (`TauCeti.TopCat.isLimitFanPreimageSkeletonZeroCohomologyToFiber`), as `p⁻¹(X⁰)` is the disjoint
  union of these fibres over the base.
* **Flatness of the kernel.** A class in the kernel is flat along every path in `C` between points
  of the `0`-skeleton, not only along the `1`-cells (in the namespace `TauCeti.TopCat`,
  `kernel_ι_comp_preimageSkeletonZeroCohomologyToFiber_comp_fiberCohomologyTransport`). Such a
  path is homotopic, relative to its end points, to a path in the `1`-skeleton `X¹`
  (`TauCeti.exists_path_homotopic_skeletonLT`), and transport depends only on the homotopy class.
  A class of the kernel is killed by the connecting map of the triple
  `(p⁻¹(X¹), p⁻¹(X⁰), p⁻¹(X⁻¹))`
  (`TauCeti.TopCat.kernel_ι_oneCellCohomologyTransportDifference_comp_singularCohomologyδ`), so by
  exactness it is the restriction of a class over `X¹`, whose restrictions to the fibres are flat
  along every path in `X¹`
  (`TauCeti.TopCat.singularCohomologyMap_inclusion_comp_fiberCohomologyTransport`).
* For a CW complex `B`, every point is joined by a path to a point of the `0`-skeleton
  (`TauCeti.exists_joined_skeletonLT`), so a family over the `0`-cells that is flat along all paths
  between them extends to a flat section by transport, and this extension is unique. This gives
  `H⁰(B; Hq(F; M)) ≅ ker` (`TauCeti.TopCat.serreFiberCohomology₀IsoKernel`), which restricts a
  flat section to the fibres over the points of the `0`-skeleton.

## Main definitions

* `TauCeti.TopCat.serreFiberCohomology₀IsoKernel`: the flat sections of `Hq(F; M)` are the kernel
  of the transport differences.
* `TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology`:
  `E₂^{0,q} ≅ H⁰(B; Hq(F; M))`.

## Main results

In the namespace `TauCeti.TopCat`:

* `kernel_ι_comp_preimageSkeletonZeroCohomologyToFiber_comp_fiberCohomologyTransport`: the kernel
  of the transport differences is flat along every path in `C` between points of the `0`-skeleton.
* `cohomology₀Eval_comp_fiberCohomologyTransport`: transport along a path carries the value of a
  flat section of `Hq(F; M)` at its start to its value at its end.
* `serreFiberCohomology₀IsoKernel_inv_comp_cohomology₀Eval`: the flat section extending a class of
  the kernel takes at a point `b` the transport of its restriction to the fibre over a point of the
  `0`-skeleton, along any path to `b`.
* `homologyπ_comp_serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_hom`: the value at a
  point of the `0`-skeleton of the flat section of a class of `E₂^{0,q}` is the restriction of a
  representative on the first page to the fibre over that point.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence, with local coefficients).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 5.1.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B]

/-! ### Flatness of the kernel of the transport differences -/

section Flat

variable {C D : Set B} [RelCWComplex C D] (R : Type u) [Ring R] (k : Type*) [Ring k]
  [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R) (hp : serreFibrations p)

/-- A class over the `0`-skeleton that is the restriction of a class over the `1`-skeleton restricts
to the fibre over a point `b` of the `0`-skeleton as that class does. -/
private lemma singularCohomologyMap_innerToTotal_comp_preimageSkeletonZeroCohomologyToFiber
    (q : ℕ) {b : B} (hb : b ∈ (skeletonLT C ((0 + 1 : ℕ) : ℕ∞) : Set B)) :
    TopPair.singularCohomologyMap (TopTriple.innerToTotal.app (preimageSkeletonTriple p C 0)) q ≫
        preimageSkeletonZeroCohomologyToFiber p C R k M q hb =
      (TopTriple.totalPair.obj (preimageSkeletonTriple p C 0)).singularCohomologyπ
          (ModuleCat.of R R) k M q ≫
        _root_.TopCat.singularCohomologyMap (_root_.TopCat.ofHom (ContinuousMap.inclusion
          (preimage_mono (f := p) (singleton_subset_iff.2
            (skeletonLT_subset_skeletonLT_succ C (0 + 1) hb))))) q := by
  have hι : fiberToPreimageSkeletonZero p C hb ≫
      TopPair.Hom.fst (TopTriple.innerToTotal.app (preimageSkeletonTriple p C 0)) =
        _root_.TopCat.ofHom (ContinuousMap.inclusion (preimage_mono (f := p)
          (singleton_subset_iff.2 (skeletonLT_subset_skeletonLT_succ C (0 + 1) hb)))) := by
    ext e
    exact Subtype.ext (coe_fiberToPreimageSkeletonZero_apply hb e)
  rw [preimageSkeletonZeroCohomologyToFiber_def, ← hι, _root_.TopCat.singularCohomologyMap_comp]
  -- The relative-to-absolute maps are natural in the pair, up to unfolding the pairs of the triple.
  exact (TopPair.singularCohomologyπ_naturality_assoc _ q _).symm

/-- **Flatness of the kernel along paths in the `1`-skeleton.** A class in the kernel of the
transport differences is the restriction of a class over the `1`-skeleton, so its restrictions to
the fibres over points of the `0`-skeleton are carried to one another by transport along every path
in the `1`-skeleton. -/
private lemma kernel_ι_comp_fiberCohomologyTransport_of_mem (q : ℕ) {b₀ b₁ : B}
    (hb₀ : b₀ ∈ (skeletonLT C ((0 + 1 : ℕ) : ℕ∞) : Set B))
    (hb₁ : b₁ ∈ (skeletonLT C ((0 + 1 : ℕ) : ℕ∞) : Set B)) (γ : Path b₀ b₁)
    (hγ : ∀ t, γ t ∈ (skeletonLT C ((0 + 1 + 1 : ℕ) : ℕ∞) : Set B)) :
    kernel.ι (oneCellCohomologyTransportDifference C R k M hp q) ≫
        preimageSkeletonZeroCohomologyToFiber p C R k M q hb₀ ≫
          fiberCohomologyTransport hp (ModuleCat.of R R) k M q γ =
      kernel.ι (oneCellCohomologyTransportDifference C R k M hp q) ≫
        preimageSkeletonZeroCohomologyToFiber p C R k M q hb₁ := by
  have hflat := singularCohomologyMap_inclusion_comp_fiberCohomologyTransport hp
    (ModuleCat.of R R) k M q γ hγ
  ext x
  -- By exactness of the sequence of the triple, `x` is the restriction of a class `y` over `X¹`.
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((preimageSkeletonTriple p C 0).singularCohomology_exact_inner (ModuleCat.of R R) k M q
      (q + 1)) (kernel.ι (oneCellCohomologyTransportDifference C R k M hp q) x)
    (ConcreteCategory.congr_hom
      (kernel_ι_oneCellCohomologyTransportDifference_comp_singularCohomologyδ R k M hp q) x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [← hy]
  simp only [← LinearMap.comp_apply, ← ModuleCat.hom_comp]
  rw [singularCohomologyMap_innerToTotal_comp_preimageSkeletonZeroCohomologyToFiber R k M q hb₀,
    singularCohomologyMap_innerToTotal_comp_preimageSkeletonZeroCohomologyToFiber R k M q hb₁,
    Category.assoc, hflat]

/-- **The kernel of the transport differences is flat along every path in `C`.** Let `x` be a class
of `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)` whose restrictions to the fibres over the two end points of every
`1`-cell are carried to one another by transport along it. Then for every path `γ` in `C` between
two points `b₀` and `b₁` of the `0`-skeleton, transport along `γ` carries the restriction of `x` to
the fibre over `b₀` to its restriction to the fibre over `b₁`. -/
@[reassoc]
theorem kernel_ι_comp_preimageSkeletonZeroCohomologyToFiber_comp_fiberCohomologyTransport (q : ℕ)
    {b₀ b₁ : B} (hb₀ : b₀ ∈ (skeletonLT C ((0 + 1 : ℕ) : ℕ∞) : Set B))
    (hb₁ : b₁ ∈ (skeletonLT C ((0 + 1 : ℕ) : ℕ∞) : Set B)) (γ : Path b₀ b₁) (hγ : ∀ t, γ t ∈ C) :
    kernel.ι (oneCellCohomologyTransportDifference C R k M hp q) ≫
        preimageSkeletonZeroCohomologyToFiber p C R k M q hb₀ ≫
          fiberCohomologyTransport hp (ModuleCat.of R R) k M q γ =
      kernel.ι (oneCellCohomologyTransportDifference C R k M hp q) ≫
        preimageSkeletonZeroCohomologyToFiber p C R k M q hb₁ := by
  -- Compress `γ`, a path in `C`, into the `1`-skeleton relative to its end points.
  have hAC : (skeletonLT C ((1 + 1 : ℕ) : ℕ∞) : Set B) ⊆ C := (skeletonLT C _).subset_complex
  have hX : ∀ {b : B}, b ∈ (skeletonLT C ((0 + 1 : ℕ) : ℕ∞) : Set B) →
      b ∈ (skeletonLT C ((1 + 1 : ℕ) : ℕ∞) : Set B) := fun hb ↦
    skeletonLT_subset_skeletonLT_succ C (0 + 1) hb
  let γC : Path (inclusion hAC ⟨b₀, hX hb₀⟩) (inclusion hAC ⟨b₁, hX hb₁⟩) :=
    { toFun t := ⟨γ t, hγ t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  obtain ⟨γ', hγ'⟩ := exists_path_homotopic_skeletonLT (by norm_num) rfl hAC γC
  -- Forgetting that `γC` lies in `C` gives back `γ`.
  have hγC : γC.map continuous_subtypeVal = γ := Path.ext rfl
  have hγγ' : ((γ'.map (continuous_inclusion hAC)).map continuous_subtypeVal).Homotopic γ :=
    hγC ▸ hγ'.map ⟨Subtype.val, continuous_subtypeVal⟩
  rw [← fiberCohomologyTransport_congr hp _ k M q hγγ']
  -- Pushing `γ'` into `B` does not move its points, which lie in the `1`-skeleton: the point
  -- `((γ'.map _).map _) t` of `B` is `γ' t` by definition of `Path.map` and `Set.inclusion`. (The
  -- skeleton indices `↑(1 + 1)` and `↑(0 + 1 + 1)` agree only up to the casts to `ℕ∞`, so this is
  -- stated by definitional unfolding rather than by rewriting.)
  exact kernel_ι_comp_fiberCohomologyTransport_of_mem R k M hp q hb₀ hb₁ _
    fun t ↦ (γ'.toFun t).property

end Flat

/-! ### Flat sections and the kernel of the transport differences -/

section FlatSection

variable [CWComplex (univ : Set B)] (R : Type u) [Ring R] (k : Type*) [Ring k]
  [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R) (hp : serreFibrations p)

/-- **Two transports of a class of the kernel agree.** For points `b₀` and `b₁` of the `0`-skeleton
and paths from them to a common point `b`, transporting the restrictions of a class of the kernel to
the fibres over `b₀` and `b₁` along these paths gives the same class over `b`. -/
private lemma kernel_ι_comp_fiberCohomologyTransport_eq (q : ℕ) {b₀ b₁ b : B}
    (hb₀ : b₀ ∈ (skeletonLT (univ : Set B) ((0 + 1 : ℕ) : ℕ∞) : Set B))
    (hb₁ : b₁ ∈ (skeletonLT (univ : Set B) ((0 + 1 : ℕ) : ℕ∞) : Set B)) (γ₀ : Path b₀ b)
    (γ₁ : Path b₁ b) :
    kernel.ι (oneCellCohomologyTransportDifference univ R k M hp q) ≫
        preimageSkeletonZeroCohomologyToFiber p univ R k M q hb₀ ≫
          fiberCohomologyTransport hp (ModuleCat.of R R) k M q γ₀ =
      kernel.ι (oneCellCohomologyTransportDifference univ R k M hp q) ≫
        preimageSkeletonZeroCohomologyToFiber p univ R k M q hb₁ ≫
          fiberCohomologyTransport hp (ModuleCat.of R R) k M q γ₁ := by
  rw [← kernel_ι_comp_preimageSkeletonZeroCohomologyToFiber_comp_fiberCohomologyTransport_assoc R k
    M hp q hb₀ hb₁ (γ₀.trans γ₁.symm) (fun _ ↦ mem_univ _)]
  simp only [fiberCohomologyTransport_trans, Category.assoc, fiberCohomologyTransport_symm_comp,
    Category.comp_id]

/-- Every point of a CW complex is joined by a path to a point of its `0`-skeleton. -/
private lemma exists_mem_skeletonLT_one_nonempty_path (b : B) :
    ∃ a ∈ (skeletonLT (univ : Set B) ((0 + 1 : ℕ) : ℕ∞) : Set B), Nonempty (Path a b) := by
  obtain ⟨a, ⟨γ⟩⟩ := exists_joined_skeletonLT (C := (univ : Set B)) (n := 0) rfl
    (skeletonLT (univ : Set B) _).subset_complex ⟨b, mem_univ b⟩
  exact ⟨a, a.property, ⟨γ.map continuous_subtypeVal⟩⟩

/-- A point of the `0`-skeleton joined to `b`. -/
private def zeroSkeletonPoint (b : B) : B :=
  (exists_mem_skeletonLT_one_nonempty_path b).choose

private lemma zeroSkeletonPoint_mem (b : B) :
    zeroSkeletonPoint b ∈ (skeletonLT (univ : Set B) ((0 + 1 : ℕ) : ℕ∞) : Set B) :=
  (exists_mem_skeletonLT_one_nonempty_path b).choose_spec.1

/-- A path from `zeroSkeletonPoint b` to `b`. -/
private def zeroSkeletonPath (b : B) : Path (zeroSkeletonPoint b) b :=
  (exists_mem_skeletonLT_one_nonempty_path b).choose_spec.2.some

omit [T2Space B] [CWComplex (univ : Set B)] in
/-- The values of a flat section of the fibre cohomology are carried to one another by transport. -/
@[reassoc]
lemma cohomology₀Eval_comp_fiberCohomologyTransport (q : ℕ) {b₀ b₁ : B} (γ : Path b₀ b₁) :
    (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) k M q).cohomology₀Eval b₀ ≫
        (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) k M q (.mk b₀)).hom ≫
          fiberCohomologyTransport hp (ModuleCat.of R R) k M q γ =
      (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) k M q).cohomology₀Eval b₁ ≫
        (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) k M q (.mk b₁)).hom := by
  rw [← LocalCoefficientSystem.map_cohomology₀Eval _ (x := .mk b₀) (y := .mk b₁)
      (Path.Homotopic.Quotient.mk γ),
    serreFiberCohomologyLocalSystem_map_mk hp (ModuleCat.of R R) k M q (b₀ := .mk b₀)
      (b₁ := .mk b₁) γ]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The flat section extending a class of the kernel: its value at `b` is the transport of its
restriction to the fibre over a point of the `0`-skeleton joined to `b`. -/
private def kernelCone (q : ℕ) :
    Cone (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) k M q) where
  pt := kernel (oneCellCohomologyTransportDifference univ R k M hp q)
  π :=
    { app b := kernel.ι _ ≫
        preimageSkeletonZeroCohomologyToFiber p univ R k M q (zeroSkeletonPoint_mem b.as) ≫
          fiberCohomologyTransport hp (ModuleCat.of R R) k M q (zeroSkeletonPath b.as) ≫
            (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) k M q b).inv
      naturality b₀ b₁ g := by
        induction g using Path.Homotopic.Quotient.ind with | mk γ =>
        have h := kernel_ι_comp_fiberCohomologyTransport_eq R k M hp q
          (zeroSkeletonPoint_mem b₀.as) (zeroSkeletonPoint_mem b₁.as)
          ((zeroSkeletonPath b₀.as).trans γ) (zeroSkeletonPath b₁.as)
        rw [fiberCohomologyTransport_trans] at h
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc,
          serreFiberCohomologyLocalSystem_map_mk, Iso.inv_hom_id_assoc]
        simp only [← Category.assoc] at h ⊢
        rw [h] }

/-- The flat section extending a class of the kernel of the transport differences. -/
private def kernelToCohomology₀ (q : ℕ) :
    kernel (oneCellCohomologyTransportDifference univ R k M hp q) ⟶
      (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) k M q).cohomology 0 :=
  (LocalCoefficientSystem.isLimitCohomology₀Cone _).lift (kernelCone R k M hp q)

private lemma kernelToCohomology₀_comp_cohomology₀Eval (q : ℕ) (b : B) :
    kernelToCohomology₀ R k M hp q ≫ LocalCoefficientSystem.cohomology₀Eval _ b =
      kernel.ι _ ≫
        preimageSkeletonZeroCohomologyToFiber p univ R k M q (zeroSkeletonPoint_mem b) ≫
          fiberCohomologyTransport hp (ModuleCat.of R R) k M q (zeroSkeletonPath b) ≫
            (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) k M q _).inv :=
  (LocalCoefficientSystem.isLimitCohomology₀Cone _).fac _ (FundamentalGroupoid.mk b)

/-- The values of the flat sections at the centres of the `0`-cells. -/
private def cohomology₀Fan (q : ℕ) :
    Fan fun i : cell (univ : Set B) 0 ↦
      (p.fiber (zeroCellCenter univ i)).singularCohomology (ModuleCat.of R R) k M q :=
  Fan.mk ((serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) k M q).cohomology 0) fun i ↦
    (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) k M q).cohomology₀Eval
        (zeroCellCenter univ i) ≫
      (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) k M q (.mk _)).hom

/-- The restriction of a flat section of `Hq(F; M)` to the fibres over the points of the
`0`-skeleton, a class of `Hq(p⁻¹(X⁰); M)`. -/
private def cohomology₀ToPreimageSkeletonZero (q : ℕ) :
    (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) k M q).cohomology 0 ⟶
      (preimageSkeletonPair p univ 0).singularCohomology (ModuleCat.of R R) k M q :=
  (isLimitFanPreimageSkeletonZeroCohomologyToFiber univ R k M hp q).lift (cohomology₀Fan R k M hp q)

/-- The restriction of a flat section to the fibre over a point of the `0`-skeleton is its value
there. -/
@[reassoc]
private lemma cohomology₀ToPreimageSkeletonZero_comp_preimageSkeletonZeroCohomologyToFiber (q : ℕ)
    {b : B} (hb : b ∈ (skeletonLT (univ : Set B) ((0 + 1 : ℕ) : ℕ∞) : Set B)) :
    cohomology₀ToPreimageSkeletonZero R k M hp q ≫
        preimageSkeletonZeroCohomologyToFiber p univ R k M q hb =
      LocalCoefficientSystem.cohomology₀Eval _ b ≫
        (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) k M q _).hom := by
  -- Every point of the `0`-skeleton is the centre of a `0`-cell.
  obtain ⟨i, hi⟩ := (zeroCellEquiv (univ : Set B)).surjective ⟨b, hb⟩
  rw [zeroCellEquiv_apply] at hi
  obtain rfl : (zeroCellCenter univ i : B) = b := congrArg Subtype.val hi
  exact (isLimitFanPreimageSkeletonZeroCohomologyToFiber univ R k M hp q).fac
    (cohomology₀Fan R k M hp q) ⟨i⟩

/-- The restriction of a flat section to the fibres over the points of the `0`-skeleton lies in the
kernel of the transport differences. -/
private lemma cohomology₀ToPreimageSkeletonZero_comp_oneCellCohomologyTransportDifference
    (q : ℕ) :
    cohomology₀ToPreimageSkeletonZero R k M hp q ≫
      oneCellCohomologyTransportDifference univ R k M hp q = 0 := by
  refine (comp_oneCellCohomologyTransportDifference_eq_zero_iff R k M hp q _).2 fun j ↦ ?_
  rw [cohomology₀ToPreimageSkeletonZero_comp_preimageSkeletonZeroCohomologyToFiber,
    cohomology₀ToPreimageSkeletonZero_comp_preimageSkeletonZeroCohomologyToFiber_assoc,
    cohomology₀Eval_comp_fiberCohomologyTransport]

/-- **Flat sections of the fibre cohomology are the kernel of the transport differences.** For a
Serre fibration `p` over a CW complex `B`, restricting a flat section of the local system of fibre
cohomology `Hq(F; M)` to the fibres over the points of the `0`-skeleton identifies the zeroth
cohomology `H⁰(B; Hq(F; M))` with the classes of `Hq(p⁻¹(X⁰); M)` whose restrictions to the end
fibres of every `1`-cell are carried to one another by transport along it. -/
def serreFiberCohomology₀IsoKernel (q : ℕ) :
    (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) k M q).cohomology 0 ≅
      kernel (oneCellCohomologyTransportDifference univ R k M hp q) where
  hom := kernel.lift _ (cohomology₀ToPreimageSkeletonZero R k M hp q)
    (cohomology₀ToPreimageSkeletonZero_comp_oneCellCohomologyTransportDifference R k M hp q)
  inv := kernelToCohomology₀ R k M hp q
  hom_inv_id := LocalCoefficientSystem.cohomology₀_hom_ext _ fun b ↦ by
    rw [Category.assoc, kernelToCohomology₀_comp_cohomology₀Eval, kernel.lift_ι_assoc,
      cohomology₀ToPreimageSkeletonZero_comp_preimageSkeletonZeroCohomologyToFiber_assoc,
      cohomology₀Eval_comp_fiberCohomologyTransport_assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (kernel.ι _)]
    refine (isLimitFanPreimageSkeletonZeroCohomologyToFiber univ R k M hp q).hom_ext fun ⟨i⟩ ↦ ?_
    simp only [Fan.mk_π_app, Category.assoc, kernel.lift_ι, Category.id_comp,
      cohomology₀ToPreimageSkeletonZero_comp_preimageSkeletonZeroCohomologyToFiber]
    rw [← Category.assoc, kernelToCohomology₀_comp_cohomology₀Eval]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact kernel_ι_comp_preimageSkeletonZeroCohomologyToFiber_comp_fiberCohomologyTransport R k M hp
      q _ _ _ fun _ ↦ mem_univ _

/-- The identification `H⁰(B; Hq(F; M)) ≅ ker` restricts a flat section to the fibre over a point
of the `0`-skeleton by taking its value there. -/
@[reassoc (attr := simp)]
lemma serreFiberCohomology₀IsoKernel_hom_comp_ι_comp_preimageSkeletonZeroCohomologyToFiber
    (q : ℕ) {b : B} (hb : b ∈ (skeletonLT (univ : Set B) ((0 + 1 : ℕ) : ℕ∞) : Set B)) :
    (serreFiberCohomology₀IsoKernel R k M hp q).hom ≫
        kernel.ι (oneCellCohomologyTransportDifference univ R k M hp q) ≫
          preimageSkeletonZeroCohomologyToFiber p univ R k M q hb =
      LocalCoefficientSystem.cohomology₀Eval _ b ≫
        (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) k M q _).hom := by
  rw [serreFiberCohomology₀IsoKernel, kernel.lift_ι_assoc,
    cohomology₀ToPreimageSkeletonZero_comp_preimageSkeletonZeroCohomologyToFiber]

/-- The flat section that `H⁰(B; Hq(F; M)) ≅ ker` assigns to a class of the kernel takes at a
point `b` the transport, along any path `γ` from a point `b₀` of the `0`-skeleton to `b`, of the
restriction of that class to the fibre over `b₀`. -/
@[reassoc]
lemma serreFiberCohomology₀IsoKernel_inv_comp_cohomology₀Eval (q : ℕ) {b₀ b : B}
    (hb₀ : b₀ ∈ (skeletonLT (univ : Set B) ((0 + 1 : ℕ) : ℕ∞) : Set B)) (γ : Path b₀ b) :
    (serreFiberCohomology₀IsoKernel R k M hp q).inv ≫
        LocalCoefficientSystem.cohomology₀Eval _ b ≫
          (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) k M q _).hom =
      kernel.ι (oneCellCohomologyTransportDifference univ R k M hp q) ≫
        preimageSkeletonZeroCohomologyToFiber p univ R k M q hb₀ ≫
          fiberCohomologyTransport hp (ModuleCat.of R R) k M q γ := by
  rw [serreFiberCohomology₀IsoKernel, ← Category.assoc, kernelToCohomology₀_comp_cohomology₀Eval]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact kernel_ι_comp_fiberCohomologyTransport_eq R k M hp q _ hb₀ _ γ

end FlatSection

/-! ### The column `s = 0` of the second page -/

section SecondPage

variable [CWComplex (univ : Set B)] (R : Type u) [Ring R] (k : Type*) [Ring k]
  [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R) (hp : serreFibrations p)

/-- **The column `s = 0` of the second page of the cohomological Serre spectral sequence with local
coefficients.** For a Serre fibration `p : E ⟶ B` over a CW complex `B`, the object `E₂^{0,q}` of
the second page, at `st = (s, t)` with `s = 0` and `t = q`, is the zeroth cohomology
`H⁰(B; Hq(F; M))` of `B` with values in the local system of fibre cohomology. -/
def serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology (q : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = 0) (ht : st.2 = q) :
    ((serreCohomologySpectralSequence (univ : Set B) p R k M).page 2 (by norm_num)).X st ≅
      (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) k M q).cohomology 0 :=
  serreCohomologySpectralSequenceSecondPageXZeroIsoKernel univ R k M hp q st hs ht ≪≫
    (serreFiberCohomology₀IsoKernel R k M hp q).symm

/-- Under `TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology`, the value at
a point `b` of the `0`-skeleton of the flat section of a class of the second page is the restriction
to the fibre over `b` of a cycle of the first page representing it, read in
`E₁^{0,q} = Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)`
(`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair`). -/
@[reassoc]
lemma homologyπ_comp_serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_hom (q : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = 0) (ht : st.2 = q) {b : B}
    (hb : b ∈ (skeletonLT (univ : Set B) ((0 + 1 : ℕ) : ℕ∞) : Set B)) :
    ((serreCohomologySpectralSequence (univ : Set B) p R k M).page 1 le_rfl).homologyπ st ≫
        ((serreCohomologySpectralSequence (univ : Set B) p R k M).iso 1 2 st rfl le_rfl).hom ≫
        (serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology R k M hp q st hs ht).hom ≫
        LocalCoefficientSystem.cohomology₀Eval _ b ≫
        (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) k M q _).hom =
      ((serreCohomologySpectralSequence (univ : Set B) p R k M).page 1 le_rfl).iCycles st ≫
        (serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair univ R k M 0 q st
          (by simpa using hs) (by rw [hs, ht, zero_add])).hom ≫
        preimageSkeletonZeroCohomologyToFiber p univ R k M q hb := by
  rw [serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology, Iso.trans_hom, Iso.symm_hom,
    Category.assoc,
    ← serreFiberCohomology₀IsoKernel_hom_comp_ι_comp_preimageSkeletonZeroCohomologyToFiber,
    Iso.inv_hom_id_assoc,
    homologyπ_comp_serreCohomologySpectralSequenceSecondPageXZeroIsoKernel_hom_comp_ι_assoc]

end SecondPage

end TopCat

end TauCeti
