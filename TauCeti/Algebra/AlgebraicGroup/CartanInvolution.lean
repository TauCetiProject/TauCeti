/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Topology.Algebra.PointTopology.Functoriality

/-!
# Cartan involutions of real affine algebraic groups

Let `H` be an affine group scheme over `ℝ`, given by its commutative coordinate Hopf algebra, so
that its complex points are the `ℝ`-algebra homomorphisms `H →ₐ[ℝ] ℂ`. Complex conjugation acts on
them by `g ↦ conj g`, postcomposition with `star`. An involution `θ` of `H`, that is a
coordinate Hopf-algebra automorphism with `θ ∘ θ = 1`, twists this action to `g ↦ θ(conj g)`.
Its fixed points

```text
H^(θ)(ℝ) = {g ∈ H(ℂ) : g = θ(conj g)}
```

are the real points of the real form `H^(θ)` of `H` defined by `θ`. The involution `θ` is a
**Cartan involution** when `H^(θ)(ℝ)` is compact, in the topology of the complex points. That
topology is the point topology, induced from the product topology on `H → ℂ`; when `H` is of finite
type it is the usual topology on the complex points of an affine variety.

For the identity involution the twisted real form is `H` itself, so the identity is a Cartan
involution exactly when the real points of `H` are compact (`TauCeti.isCartanInvolution_refl_iff`).
For `GLₙ` the standard example is inverse transpose, whose twisted real form is the unitary group
(`TauCeti.GeneralLinear.isCartanInvolution_inverseTransposeCoordinateIso`).

For real affine group schemes `G₁ = Spec H₁` and `G₂ = Spec H₂`, the coordinate Hopf algebra of
`G₁ × G₂` is `H₁ ⊗[ℝ] H₂`, and automorphisms `θ₁`, `θ₂` of the factors give the product
automorphism `θ₁ × θ₂`, represented by `CommHopfAlgCat.tensorProductCongr θ₁ θ₂`. Its twisted
real points are the products of the twisted real points of `θ₁` and `θ₂`
(`TauCeti.twistedRealPoints_tensorProductCongr`), and these always contain the identity point.
Hence `θ₁ × θ₂` is a Cartan involution exactly when `θ₁` and `θ₂` are
(`TauCeti.isCartanInvolution_tensorProductCongr_iff`).

## Main definitions

* `TauCeti.twistedRealPoints`: the complex points `g` of `H` with `g = θ(conj g)`.
* `TauCeti.twistedRealPointsSubgroup`: the twisted real points as a subgroup of the complex points.
* `TauCeti.IsCartanInvolution`: `θ` is an involution whose twisted real points are compact.

## Main results

* `TauCeti.mem_twistedRealPoints_iff_comp_eq`: a complex point is twisted-real exactly when
  precomposing it with `θ` is the same as postcomposing it with complex conjugation.
* `TauCeti.isCartanInvolution_iff_isCompact`: the compactness condition, read in the point
  topology on the complex points.
* `TauCeti.IsCartanInvolution.compactSpace_twistedRealPointsSubgroup`: the twisted real points of a
  Cartan involution form a compact group.
* `TauCeti.twistedRealPoints_conj`: precomposition identifies the twisted real points of
  conjugate automorphisms.
* `TauCeti.IsCartanInvolution.of_surjective`: a Cartan involution restricts to a Cartan involution
  along every closed immersion which intertwines it with an automorphism of the source.
* `TauCeti.isCartanInvolution_conj_iff`: Cartan involutions transport across coordinate
  isomorphisms.
* `TauCeti.mapDomain_comp_eq_mapDomain_conj_of_comp_mem_twistedRealPoints`: if the image of a point
  `q` is twisted-real, then `ψ(q)` and `conj q` have the same image, for a homomorphism that
  intertwines `θ` with `ψ`.
* `TauCeti.IsCartanInvolution.of_forall_exists_comp_eq`: Cartan involutions pass to quotients on
  which twisted real points lift.
* `TauCeti.IsCartanInvolution.isCompact_setOf_comp_eq`: the real points fixed by a Cartan involution
  form a compact set.
* `TauCeti.isCartanInvolution_refl_iff`: the identity is a Cartan involution exactly when the real
  points are compact.
* `TauCeti.one_mem_twistedRealPoints`: the identity point is twisted-real for every automorphism.
* `TauCeti.twistedRealPoints_tensorProductCongr`: the twisted real points of a product automorphism
  are the pairs of twisted real points of the factors.
* `TauCeti.isCartanInvolution_tensorProductCongr_iff`: a product automorphism `θ₁ × θ₂` is a
  Cartan involution exactly when `θ₁` and `θ₂` are.

## References

* J. S. Milne, *Introduction to Shimura varieties*, notes, version of 16 September 2017, §1,
  definition (9) and Example 1.17(a), p. 15.
-/

public section

open CategoryTheory Topology

namespace TauCeti

universe u v

variable {H K : CommHopfAlgCat.{v} ℝ}

/-- **The twisted real points of an automorphism `θ` of a real affine group scheme**: the complex
points `p` with `p = θ(conj p)`, where `conj p` is the complex conjugate of `p`. The point
`θ(conj p)` is `h ↦ star (p (θ h))`, so `p = θ(conj p)` is the condition
`p h = star (p (θ h))` for all `h`. When `θ` is an involution these are the real points of the
real form of `H` twisted by `θ`. -/
def twistedRealPoints (θ : H ≅ H) : Set (H →ₐ[ℝ] ℂ) :=
  {p | ∀ h : H, p h = star (p (θ.hom.hom h))}

/-- A complex point `p` is twisted-real exactly when `p h = star (p (θ h))` for every `h`. -/
@[simp]
theorem mem_twistedRealPoints_iff {θ : H ≅ H} {p : H →ₐ[ℝ] ℂ} :
    p ∈ twistedRealPoints θ ↔ ∀ h : H, p h = star (p (θ.hom.hom h)) :=
  Iff.rfl

/-- A complex point is twisted-real exactly when precomposing it with `θ` is the same as
postcomposing it with complex conjugation: this is `p = θ(conj p)` with complex conjugation applied
to both sides. -/
theorem mem_twistedRealPoints_iff_comp_eq {θ : H ≅ H} {p : H →ₐ[ℝ] ℂ} :
    p ∈ twistedRealPoints θ ↔
      p.comp (θ.hom.hom : H →ₐ[ℝ] H) = (Complex.conjAe : ℂ →ₐ[ℝ] ℂ).comp p := by
  simp only [mem_twistedRealPoints_iff, AlgHom.ext_iff, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Complex.conjAe_coe, starRingEnd_apply]
  exact forall_congr' fun _ ↦ eq_star_iff_eq_star

/-- **The group of twisted real points** of an automorphism `θ` of a real affine group: the complex
points `p` whose image under `θ` is the complex conjugate of `p`. Its elements are the points of
`TauCeti.twistedRealPoints`. -/
noncomputable def twistedRealPointsSubgroup (θ : H ≅ H) : Subgroup (WithConv (H →ₐ[ℝ] ℂ)) :=
  (BialgHom.mapDomain θ.hom.hom).eqLocus (AlgHom.mapValue (Complex.conjAe : ℂ →ₐ[ℝ] ℂ))

/-- The twisted real points are the complex points whose image under `θ` is their complex
conjugate. -/
theorem mem_twistedRealPointsSubgroup_iff_mapDomain_eq {θ : H ≅ H} {p : WithConv (H →ₐ[ℝ] ℂ)} :
    p ∈ twistedRealPointsSubgroup θ ↔
      BialgHom.mapDomain θ.hom.hom p = AlgHom.mapValue (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) p :=
  Iff.rfl

/-- The elements of the group of twisted real points are the twisted real points. -/
@[simp]
theorem mem_twistedRealPointsSubgroup_iff {θ : H ≅ H} {p : WithConv (H →ₐ[ℝ] ℂ)} :
    p ∈ twistedRealPointsSubgroup θ ↔ p.ofConv ∈ twistedRealPoints θ := by
  rw [mem_twistedRealPoints_iff_comp_eq, ← WithConv.toConv_injective.eq_iff,
    ← BialgHom.mapDomain_apply, ← AlgHom.mapValue_apply,
    mem_twistedRealPointsSubgroup_iff_mapDomain_eq]

/-- The underlying set of the group of twisted real points is the set of twisted real points. -/
@[simp]
theorem coe_twistedRealPointsSubgroup (θ : H ≅ H) :
    (twistedRealPointsSubgroup θ : Set (WithConv (H →ₐ[ℝ] ℂ))) =
      WithConv.ofConv ⁻¹' twistedRealPoints θ :=
  Set.ext fun _ ↦ mem_twistedRealPointsSubgroup_iff

/-- The twisted real points are stable under complex conjugation. -/
theorem mapValue_conj_mem_twistedRealPointsSubgroup {θ : H ≅ H} {p : WithConv (H →ₐ[ℝ] ℂ)}
    (hp : p ∈ twistedRealPointsSubgroup θ) :
    AlgHom.mapValue (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) p ∈ twistedRealPointsSubgroup θ := by
  rw [mem_twistedRealPointsSubgroup_iff_mapDomain_eq] at hp ⊢
  rw [BialgHom.mapDomain_mapValue_apply, hp]

/-- **Lifts of twisted real points.** Let `f` represent a homomorphism from the group of `K` to that
of `H` which intertwines an automorphism `θ` of the target with an automorphism `ψ` of the source.
If the image of a complex point `q` is a twisted real point of `θ`, then `ψ(q)` and `conj q` have
the same image. -/
theorem mapDomain_comp_eq_mapDomain_conj_of_comp_mem_twistedRealPoints {θ : H ≅ H} {ψ : K ≅ K}
    {f : H ⟶ K} (hcomm : θ.hom ≫ f = f ≫ ψ.hom) {q : WithConv (K →ₐ[ℝ] ℂ)}
    (hq : q.ofConv.comp f.hom.toAlgHom ∈ twistedRealPoints θ) :
    BialgHom.mapDomain f.hom (.toConv (q.ofConv.comp ψ.hom.hom.toAlgHom)) =
      BialgHom.mapDomain f.hom (AlgHom.mapValue (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) q) := by
  refine WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_)
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, AlgHom.mapValue_apply]
  exact (congrArg q.ofConv (ConcreteCategory.congr_hom hcomm x).symm).trans
    (DFunLike.congr_fun (mem_twistedRealPoints_iff_comp_eq.1 hq) x)

/-- Precomposing with a surjective algebra map that intertwines two automorphisms preserves
and reflects twisted-real membership. This is not a simp lemma because the original automorphism
and the precomposition map are not determined by the left-hand side. -/
theorem mem_twistedRealPoints_iff_comp_of_surjective {K : CommHopfAlgCat.{u} ℝ} {θ : H ≅ H}
    {ψ : K ≅ K} {f : H →ₐ[ℝ] K} (hf : Function.Surjective f)
    (hcomm : ∀ x : H, ψ.hom.hom (f x) = f (θ.hom.hom x)) {p : K →ₐ[ℝ] ℂ} :
    p ∈ twistedRealPoints ψ ↔ p.comp f ∈ twistedRealPoints θ := by
  simp only [mem_twistedRealPoints_iff, AlgHom.comp_apply, ← hcomm]
  exact hf.forall

/-- A complex point is twisted-real for the conjugate automorphism exactly when its
precomposition with the coordinate isomorphism is twisted-real for the original one. -/
@[simp high]
theorem mem_twistedRealPoints_conj_iff {e : H ≅ K} {θ : H ≅ H} {p : K →ₐ[ℝ] ℂ} :
    p ∈ twistedRealPoints (e.symm ≪≫ θ ≪≫ e) ↔
      p.comp e.hom.hom.toAlgHom ∈ twistedRealPoints θ := by
  have hcomm : e.hom ≫ (e.symm ≪≫ θ ≪≫ e).hom = θ.hom ≫ e.hom := by simp
  have hsurj : Function.Surjective e.hom.hom := (CommHopfAlgCat.ofIso e).surjective
  refine mem_twistedRealPoints_iff_comp_of_surjective hsurj fun x ↦ ?_
  simpa only [CommHopfAlgCat.hom_comp, BialgHom.comp_apply, BialgHom.coe_toAlgHom] using
    DFunLike.congr_fun (congrArg CommHopfAlgCat.Hom.hom hcomm) x

/-- The twisted real points of a conjugate automorphism correspond under precomposition
with the coordinate Hopf-algebra isomorphism. -/
theorem twistedRealPoints_conj (e : H ≅ K) (θ : H ≅ H) :
    twistedRealPoints (e.symm ≪≫ θ ≪≫ e) =
      (fun p : K →ₐ[ℝ] ℂ ↦ p.comp e.hom.hom.toAlgHom) ⁻¹' twistedRealPoints θ :=
  Set.ext fun _ ↦ mem_twistedRealPoints_conj_iff

/-- **Cartan involutions of a real affine algebraic group** (Milne, *Introduction to Shimura
varieties*, §1, definition (9)). An automorphism `θ` of the coordinate Hopf algebra is a Cartan
involution when it is an involution and its twisted real points `{g : g = θ(conj g)}` form a
compact subset of the complex points, with the topology induced from the product topology on
`H → ℂ`. -/
structure IsCartanInvolution (θ : H ≅ H) : Prop where
  /-- A Cartan involution is an involution. -/
  hom_comp_self : θ.hom ≫ θ.hom = 𝟙 H
  /-- The twisted real points of a Cartan involution are compact. -/
  isCompact : IsCompact ((fun p : H →ₐ[ℝ] ℂ ↦ (p : H → ℂ)) '' twistedRealPoints θ)

open scoped PointTopology in
/-- The compactness condition of a Cartan involution, read in the point topology on the complex
points. -/
theorem isCartanInvolution_iff_isCompact {θ : H ≅ H} :
    IsCartanInvolution θ ↔ θ.hom ≫ θ.hom = 𝟙 H ∧ IsCompact (twistedRealPoints θ) := by
  rw [PointTopology.isEmbedding_coeFn.isCompact_iff]
  exact ⟨fun h ↦ ⟨h.hom_comp_self, h.isCompact⟩, fun h ↦ ⟨h.1, h.2⟩⟩

open scoped PointTopology in
/-- The twisted real points of a Cartan involution form a compact group. -/
theorem IsCartanInvolution.compactSpace_twistedRealPointsSubgroup {θ : H ≅ H}
    (hθ : IsCartanInvolution θ) : CompactSpace (twistedRealPointsSubgroup θ) := by
  refine isCompact_iff_compactSpace.1 ?_
  rw [coe_twistedRealPointsSubgroup]
  exact PointTopology.isHomeomorph_ofConv.isClosedEmbedding.isCompact_preimage
    (isCartanInvolution_iff_isCompact.1 hθ).2

open scoped PointTopology in
/-- **Cartan involutions restrict along closed immersions.** Let the surjection `f : H → K`
represent a closed immersion `Spec K → Spec H` of affine schemes which intertwines an automorphism
`ψ` of the source with a Cartan involution `θ` of the target. Then `ψ` is a Cartan involution: its
twisted real points are those of `θ` lying in `Spec K`, a closed subset of a compact set. The
immersion need not be a homomorphism of groups. -/
theorem IsCartanInvolution.of_surjective {K : CommHopfAlgCat.{u} ℝ} {θ : H ≅ H} {ψ : K ≅ K}
    (hθ : IsCartanInvolution θ) {f : H →ₐ[ℝ] K} (hf : Function.Surjective f)
    (hcomm : ∀ x, ψ.hom.hom (f x) = f (θ.hom.hom x)) : IsCartanInvolution ψ := by
  refine isCartanInvolution_iff_isCompact.mpr ⟨?_, ?_⟩
  · ext x
    obtain ⟨x, rfl⟩ := hf x
    have hθx : θ.hom.hom (θ.hom.hom x) = x := ConcreteCategory.congr_hom hθ.hom_comp_self x
    simp [hcomm, hθx]
  · have h : twistedRealPoints ψ = (fun p ↦ p.comp f) ⁻¹' twistedRealPoints θ :=
      Set.ext fun _ ↦ mem_twistedRealPoints_iff_comp_of_surjective hf hcomm
    rw [h]
    exact (PointTopology.isClosedEmbedding_comap_of_surjective _ hf).isCompact_preimage
      (isCartanInvolution_iff_isCompact.mp hθ).2

/-- Conjugation by a real coordinate Hopf-algebra isomorphism preserves and reflects the
Cartan involution condition. -/
@[simp]
theorem isCartanInvolution_conj_iff (e : H ≅ K) {θ : H ≅ H} :
    IsCartanInvolution (e.symm ≪≫ θ ≪≫ e) ↔ IsCartanInvolution θ := by
  refine ⟨fun h ↦ h.of_surjective (f := (e.inv.hom : K →ₐ[ℝ] H))
    (CommHopfAlgCat.ofIso e.symm).surjective fun x ↦ ?_,
    fun h ↦ h.of_surjective (f := (e.hom.hom : H →ₐ[ℝ] K))
      (CommHopfAlgCat.ofIso e).surjective fun x ↦ ?_⟩ <;> simp

/-- **Cartan involutions pass to quotients on which twisted real points lift.** Let `f` represent a
homomorphism from the group of `K` to that of `H` which intertwines an involution `θ` of the target
with a Cartan involution `ψ` of the source. If every twisted real point of `θ` is the image of a
twisted real point of `ψ`, then `θ` is a Cartan involution. -/
theorem IsCartanInvolution.of_forall_exists_comp_eq {θ : H ≅ H} {ψ : K ≅ K}
    (hψ : IsCartanInvolution ψ) (f : H ⟶ K) (hcomm : θ.hom ≫ f = f ≫ ψ.hom)
    (hθ : θ.hom ≫ θ.hom = 𝟙 H)
    (hlift : ∀ p ∈ twistedRealPoints θ, ∃ q ∈ twistedRealPoints ψ, q.comp f.hom.toAlgHom = p) :
    IsCartanInvolution θ where
  hom_comp_self := hθ
  isCompact := by
    have h : (fun p : H →ₐ[ℝ] ℂ ↦ (p : H → ℂ)) '' twistedRealPoints θ =
        (fun φ : K → ℂ ↦ φ ∘ f.hom) '' ((fun q : K →ₐ[ℝ] ℂ ↦ (q : K → ℂ)) ''
          twistedRealPoints ψ) := by
      rw [Set.image_image]
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        obtain ⟨q, hq, rfl⟩ := hlift p hp
        exact ⟨q, hq, rfl⟩
      · rintro _ ⟨q, hq, rfl⟩
        refine ⟨q.comp f.hom.toAlgHom, fun x ↦ ?_, rfl⟩
        exact (hq (f.hom x)).trans
          (congrArg (fun y ↦ star (q y)) (ConcreteCategory.congr_hom hcomm x).symm)
    rw [h]
    exact hψ.isCompact.image (continuous_pi fun x ↦ continuous_apply (f.hom x))

open scoped PointTopology in
/-- **The real points fixed by a Cartan involution are compact.** A real point `p` with `θ(p) = p`
is a twisted real point, since it equals its complex conjugate, and the real points are closed in
the complex points. -/
theorem IsCartanInvolution.isCompact_setOf_comp_eq {θ : H ≅ H} (hθ : IsCartanInvolution θ) :
    IsCompact {p : H →ₐ[ℝ] ℝ | p.comp (θ.hom.hom : H →ₐ[ℝ] H) = p} := by
  have hemb : IsClosedEmbedding fun p : H →ₐ[ℝ] ℝ ↦ (Algebra.ofId ℝ ℂ).comp p :=
    PointTopology.isClosedEmbedding_map_codomain _ Complex.isometry_ofReal.isClosedEmbedding
  convert hemb.isCompact_preimage (isCartanInvolution_iff_isCompact.1 hθ).2 using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_twistedRealPoints_iff, AlgHom.ext_iff]
  exact forall_congr' fun x ↦ by simp [eq_comm]

/-- **The twisted real points of the identity are the real points**, embedded in the complex
points. -/
theorem twistedRealPoints_refl :
    twistedRealPoints (Iso.refl H) = Set.range fun q : H →ₐ[ℝ] ℝ ↦ (Algebra.ofId ℝ ℂ).comp q := by
  ext p
  simp only [mem_twistedRealPoints_iff, Iso.refl_hom, Set.mem_range]
  constructor
  · intro hp
    -- A complex point with real values is the real point `h ↦ (p h).re`.
    have hre (h : H) : ((p h).re : ℂ) = p h := Complex.conj_eq_iff_re.mp (hp h).symm
    refine ⟨{ toFun h := (p h).re
              map_one' := by simp
              map_mul' x y := by
                rw [← Complex.ofReal_inj, Complex.ofReal_mul, hre, hre, hre, map_mul]
              map_zero' := by simp
              map_add' x y := by simp
              commutes' r := by simp }, ?_⟩
    ext h
    exact hre h
  · rintro ⟨q, rfl⟩ h
    simp

/-- **The identity is a Cartan involution exactly when the real points are compact**, in the
topology induced from the product topology on `H → ℝ`. -/
theorem isCartanInvolution_refl_iff :
    IsCartanInvolution (Iso.refl H) ↔
      IsCompact (Set.range fun q : H →ₐ[ℝ] ℝ ↦ (q : H → ℝ)) := by
  have hemb : IsEmbedding fun f : H → ℝ ↦ fun h ↦ (f h : ℂ) :=
    IsEmbedding.piMap fun _ ↦ Complex.isometry_ofReal.isEmbedding
  have himage : ((fun p : H →ₐ[ℝ] ℂ ↦ (p : H → ℂ)) '' twistedRealPoints (Iso.refl H)) =
      (fun f : H → ℝ ↦ fun h ↦ (f h : ℂ)) '' Set.range fun q : H →ₐ[ℝ] ℝ ↦ (q : H → ℝ) := by
    rw [twistedRealPoints_refl, ← Set.range_comp, ← Set.range_comp]
    simp only [Function.comp_def, AlgHom.coe_comp, Algebra.ofId_apply, Complex.coe_algebraMap]
  rw [hemb.isCompact_iff, ← himage]
  exact ⟨IsCartanInvolution.isCompact, fun h ↦ ⟨by simp, h⟩⟩

section Product

open TensorProduct

/-- **The identity point is twisted-real for every automorphism**: an automorphism `θ` of the
coordinate Hopf algebra preserves the counit, and the identity point `h ↦ ε(h)` takes real values,
so it satisfies `1 = θ(conj 1)`. -/
@[simp high]
theorem one_mem_twistedRealPoints (θ : H ≅ H) :
    (1 : WithConv (H →ₐ[ℝ] ℂ)).ofConv ∈ twistedRealPoints θ := by
  intro h
  simp [AlgHom.convOne_apply, CoalgHomClass.counit_comp_apply]

/-- The twisted real points of an automorphism are nonempty: they contain the identity point. -/
theorem twistedRealPoints_nonempty (θ : H ≅ H) : (twistedRealPoints θ).Nonempty :=
  ⟨_, one_mem_twistedRealPoints θ⟩

variable {H₁ H₂ : CommHopfAlgCat.{v} ℝ}

/-- **Twisted real points of a product.** A complex point of `H₁ ⊗[ℝ] H₂`, that is a complex
point of the product group, is twisted-real for the product automorphism `θ₁ ⊗ θ₂` exactly when
its restrictions to the two factors are twisted-real for `θ₁` and for `θ₂`. -/
@[simp high]
theorem mem_twistedRealPoints_tensorProductCongr_iff {θ₁ : H₁ ≅ H₁} {θ₂ : H₂ ≅ H₂}
    {p : H₁ ⊗[ℝ] H₂ →ₐ[ℝ] ℂ} :
    p ∈ twistedRealPoints (CommHopfAlgCat.tensorProductCongr θ₁ θ₂) ↔
      p.comp Algebra.TensorProduct.includeLeft ∈ twistedRealPoints θ₁ ∧
        p.comp Algebra.TensorProduct.includeRight ∈ twistedRealPoints θ₂ := by
  rw [mem_twistedRealPoints_iff_comp_eq, mem_twistedRealPoints_iff_comp_eq,
    mem_twistedRealPoints_iff_comp_eq, CommHopfAlgCat.tensorProductCongr_hom_hom,
    Bialgebra.TensorProduct.map_toAlgHom, Algebra.TensorProduct.ext_iff]
  -- `Algebra.TensorProduct.ext_iff` splits `p ∘ (θ₁ ⊗ θ₂) = conj ∘ p` along the two inclusions;
  -- evaluating, both sides compare the same values at `x ⊗ₜ 1` and at `1 ⊗ₜ y`.
  simp only [AlgHom.ext_iff, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.map_tmul, map_one]

open scoped PointTopology in
/-- Under the identification of the complex points of `H₁ ⊗[ℝ] H₂` with pairs of complex points
(`TauCeti.PointTopology.tensorProductHomeomorph`), the twisted real points of `θ₁ ⊗ θ₂` are the
pairs of twisted real points of `θ₁` and `θ₂`. -/
theorem twistedRealPoints_tensorProductCongr (θ₁ : H₁ ≅ H₁) (θ₂ : H₂ ≅ H₂) :
    twistedRealPoints (CommHopfAlgCat.tensorProductCongr θ₁ θ₂) =
      PointTopology.tensorProductHomeomorph ℝ H₁ H₂ ℂ ⁻¹'
        (twistedRealPoints θ₁ ×ˢ twistedRealPoints θ₂) := by
  ext p
  rw [Set.mem_preimage, Set.mem_prod, PointTopology.tensorProductHomeomorph_apply_fst,
    PointTopology.tensorProductHomeomorph_apply_snd, mem_twistedRealPoints_tensorProductCongr_iff]

open scoped PointTopology in
/-- **Cartan involutions of a product**: for real affine group schemes `G₁ = Spec H₁` and
`G₂ = Spec H₂`, the product automorphism `θ₁ × θ₂` of `G₁ × G₂` is a Cartan involution exactly
when `θ₁` and `θ₂` are. The twisted real points of `θ₁ × θ₂` are the product of the twisted real
points of the factors, which is compact exactly when both factors are, since neither factor is
empty. -/
@[simp]
theorem isCartanInvolution_tensorProductCongr_iff {θ₁ : H₁ ≅ H₁} {θ₂ : H₂ ≅ H₂} :
    IsCartanInvolution (CommHopfAlgCat.tensorProductCongr θ₁ θ₂) ↔
      IsCartanInvolution θ₁ ∧ IsCartanInvolution θ₂ := by
  simp only [isCartanInvolution_iff_isCompact, twistedRealPoints_tensorProductCongr,
    Homeomorph.isCompact_preimage, CommHopfAlgCat.tensorProductCongr_hom_comp_self_eq_id_iff]
  refine ⟨fun ⟨⟨h₁, h₂⟩, hc⟩ ↦ ⟨⟨h₁, ?_⟩, ⟨h₂, ?_⟩⟩, fun ⟨⟨h₁, hc₁⟩, ⟨h₂, hc₂⟩⟩ ↦
    ⟨⟨h₁, h₂⟩, hc₁.prod hc₂⟩⟩
  · simpa only [Set.fst_image_prod _ (twistedRealPoints_nonempty θ₂)] using
      hc.image continuous_fst
  · simpa only [Set.snd_image_prod (twistedRealPoints_nonempty θ₁)] using
      hc.image continuous_snd

/-- The product of two Cartan involutions is a Cartan involution of the product. -/
theorem IsCartanInvolution.tensorProductCongr {θ₁ : H₁ ≅ H₁} {θ₂ : H₂ ≅ H₂}
    (h₁ : IsCartanInvolution θ₁) (h₂ : IsCartanInvolution θ₂) :
    IsCartanInvolution (CommHopfAlgCat.tensorProductCongr θ₁ θ₂) :=
  isCartanInvolution_tensorProductCongr_iff.2 ⟨h₁, h₂⟩

end Product

end TauCeti
