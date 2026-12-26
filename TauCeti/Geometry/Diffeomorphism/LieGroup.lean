/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Action
public import TauCeti.Geometry.Diffeomorphism.Inversion
public import TauCeti.Topology.Algebra.GroupAction.Orbit.Trivialization

/-!
# Evaluation on the diffeomorphism group of a compact Lie group

Let `G` be a compact `C^n` Lie group, and give its group `Diff(G)` of `C^n` self-diffeomorphisms
the weak Whitney topology. A `C^n` action of a Lie group on a compact manifold `M` is a continuous
homomorphism into `Diff(M)` (`Diffeomorph.smulContinuousMonoidHom`). Its underlying homomorphism
is `Diffeomorph.smulMonoidHom`, and joint smoothness gives continuity in the weak Whitney
topology. In particular the left translations
`L_a : x ↦ a * x` of `G` form a continuous homomorphism `G →ₜ* Diff(G)`. Two such actions, of `G`
on `M` and of `G'` on `M'`, act factorwise on `M × M'`, giving a continuous homomorphism
`G × G' →ₜ* Diff(M × M')` (`Diffeomorph.prodSMulContinuousMonoidHom`).

For a point `x₀ : G`, the left translations by `z * x₀⁻¹` form a continuous section
`z ↦ L_{z x₀⁻¹}` of evaluation `Diff(G) → G`, `g ↦ g x₀`, defined on all of `G`
(`TauCeti.Lie.leftTranslationSection`). So evaluation at `x₀` is a *trivial* principal bundle
with fibre the stabilizer `Diff(G, x₀)` of `x₀`: the map `g ↦ (g x₀, L_{g(x₀) x₀⁻¹}⁻¹ ∘ g)` is a
homeomorphism

`Diff(G) ≃ₜ G × Diff(G, x₀)`

with inverse `(z, h) ↦ L_{z x₀⁻¹} ∘ h` (`TauCeti.Lie.diffeomorphHomeomorphProdStabilizer`). For a
general compact manifold, evaluation is only locally trivial over the orbit of `x₀`, with local
sections built from cut-off translations in charts
(`TauCeti.exists_trivialization_diffeomorph_apply`); on a Lie group the translations of the group
itself give one section over all of `G`. For the circle `S¹ ⊆ ℂ` the section is the family of
rotations: `L_{z x₀⁻¹}` is the rotation by the angle from `x₀` to `z`.

## Main definitions

* `Diffeomorph.smulContinuousMonoidHom`: a `C^n` action of a Lie group on a compact manifold, as a
  continuous homomorphism into the diffeomorphism group.
* `Diffeomorph.prodSMulContinuousMonoidHom`: the factorwise action of `G × G'` on `M × M'`, as a
  continuous homomorphism into the diffeomorphism group of the product.
* `TauCeti.Lie.leftTranslationSection`: the section `z ↦ L_{z x₀⁻¹}` of evaluation at `x₀`.
* `TauCeti.Lie.diffeomorphHomeomorphProdStabilizer`: the trivialization
  `Diff(G) ≃ₜ G × Diff(G, x₀)` of evaluation at `x₀`.

## Main statements

* `Diffeomorph.contMDiff_apply_of_contMDiff_symm_apply`: a homomorphism `ρ` from a Lie group to a
  diffeomorphism group is jointly smooth as `(g, x) ↦ ρ g x` once `(g, x) ↦ (ρ g)⁻¹ x` is.

## References

* R. Palais, *Local triviality of the restriction map for embeddings*, Comment. Math. Helv. 34
  (1960), 305–312.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.3, Example 6.30, on compact Lie
  groups covered by their translations.
-/

public section

noncomputable section

open MulAction
open scoped Manifold ContDiff TauCeti.DiffeomorphWeakWhitney

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [CompactSpace M]
  [IsManifold I n G] [IsManifold I' n M] [MulAction G M] [ContMDiffSMul I I' n G M]

variable (I I' n G M) in
/-- **A smooth action is a continuous homomorphism into the diffeomorphism group.** A `C^n` action
of a group `G`, modelled on `I`, on a compact `C^n` manifold `M` sends `g` to the diffeomorphism
`x ↦ g • x` of `M`. This is a homomorphism `G →* Diff(M)`, and it is continuous for the weak Whitney
topology on `Diff(M)`, since the family `(g, x) ↦ g • x` is jointly `C^n`. -/
def smulContinuousMonoidHom : G →ₜ* (M ≃ₘ^n⟮I', I'⟯ M) :=
  letI : ContMDiffConstSMul I' n G M := ContMDiffSMul.contMDiffConstSMul I
  { toMonoidHom := smulMonoidHom I' n G M
    continuous_toFun := by
      apply ContMDiff.continuous_diffeomorphWeakWhitney (I' := I) (f := smulMonoidHom I' n G M)
      simp only [smulMonoidHom_apply_apply]
      exact contMDiff_smul }

@[simp]
theorem smulContinuousMonoidHom_apply_apply (g : G) (x : M) :
    smulContinuousMonoidHom I I' n G M g x = g • x := by
  have : ContMDiffConstSMul I' n G M := ContMDiffSMul.contMDiffConstSMul I
  exact smulMonoidHom_apply_apply g x

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {J : ModelWithCorners 𝕜 E'' H''}
  {E''' : Type*} [NormedAddCommGroup E'''] [NormedSpace 𝕜 E''']
  {H''' : Type*} [TopologicalSpace H'''] {J' : ModelWithCorners 𝕜 E''' H'''}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H'' G'] [Group G']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H''' M'] [CompactSpace M']
  [IsManifold J n G'] [IsManifold J' n M'] [MulAction G' M'] [ContMDiffSMul J J' n G' M']

variable (I I' J J' n G M G' M') in
/-- **Two smooth actions act factorwise on the product.** For `C^n` actions of `G` on a compact
manifold `M` and of `G'` on a compact manifold `M'`, the pair `(g, g')` acts on `M × M'` by the
diffeomorphism `(x, x') ↦ (g • x, g' • x')`. This is a homomorphism `G × G' →* Diff(M × M')`,
continuous for the weak Whitney topology since the family is jointly `C^n`. -/
def prodSMulContinuousMonoidHom : G × G' →ₜ* ((M × M') ≃ₘ^n⟮I'.prod J', I'.prod J'⟯ (M × M')) where
  toFun g := (Diffeomorph.smul I I' n g.1).prodCongr (Diffeomorph.smul J J' n g.2)
  map_one' := Diffeomorph.ext fun x ↦ Prod.ext (one_smul G x.1) (one_smul G' x.2)
  map_mul' g h := Diffeomorph.ext fun x ↦ Prod.ext (mul_smul g.1 h.1 x.1) (mul_smul g.2 h.2 x.2)
  continuous_toFun := ContMDiff.continuous_diffeomorphWeakWhitney (I' := I.prod J)
    (f := fun g : G × G' ↦ (Diffeomorph.smul I I' n g.1).prodCongr (Diffeomorph.smul J J' n g.2))
    (((contMDiff_fst.comp contMDiff_fst).smul (contMDiff_fst.comp contMDiff_snd)).prodMk
      ((contMDiff_snd.comp contMDiff_fst).smul (contMDiff_snd.comp contMDiff_snd)))

/-- The diffeomorphism of `(g, g')` is the product of the diffeomorphisms of `g` and `g'`. -/
theorem prodSMulContinuousMonoidHom_apply (g : G × G') :
    prodSMulContinuousMonoidHom I I' n G M J J' G' M' g =
      (Diffeomorph.smul I I' n g.1).prodCongr (Diffeomorph.smul J J' n g.2) :=
  (rfl)

@[simp]
theorem prodSMulContinuousMonoidHom_apply_apply (g : G × G') (x : M × M') :
    prodSMulContinuousMonoidHom I I' n G M J J' G' M' g x = (g.1 • x.1, g.2 • x.2) :=
  (rfl)

section ContMDiffApply

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {J : ModelWithCorners 𝕜 E'' H''}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H'' G'] [Group G'] [LieGroup J n G']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {m : ℕ∞ω}

/-- **Smoothness of an action from smoothness of its inverses.** For a homomorphism `ρ` from a
`C^n` Lie group `G'` to the diffeomorphism group of `M'`, if `(g, x) ↦ (ρ g)⁻¹ x` is jointly `C^n`
then so is `(g, x) ↦ ρ g x`, since `ρ g = (ρ g⁻¹)⁻¹` and inversion on `G'` is `C^n`. -/
theorem contMDiff_apply_of_contMDiff_symm_apply {ρ : G' →* (M' ≃ₘ^m⟮I', I'⟯ M')}
    (hρ : ContMDiff (J.prod I') I' n fun p : G' × M' ↦ (ρ p.1).symm p.2) :
    ContMDiff (J.prod I') I' n fun p : G' × M' ↦ ρ p.1 p.2 :=
  (hρ.comp (((contMDiff_inv J n).comp contMDiff_fst).prodMk contMDiff_snd)).congr fun p ↦ by
    simp only [Function.comp_apply, map_inv]
    rw [← inv_def, inv_inv]

end ContMDiffApply

end Diffeomorph

namespace TauCeti.Lie

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CompactSpace G] [Group G]
  [LieGroup I n G]

variable (I n) in
/-- **The left-translation section of evaluation.** For a point `x₀` of a compact `C^n` Lie group
`G`, the left translations `z ↦ L_{z x₀⁻¹}` form a continuous map `G → Diff(G)` sending `z` to a
diffeomorphism taking `x₀` to `z` (`TauCeti.Lie.leftTranslationSection_apply_self`): a section of
evaluation `Diff(G) → G` at `x₀`, defined on all of `G`. -/
def leftTranslationSection (x₀ : G) : C(G, G ≃ₘ^n⟮I, I⟯ G) :=
  (ContinuousMap.ofClass (Diffeomorph.smulContinuousMonoidHom I I n G G)).comp
    ⟨(· * x₀⁻¹), (contMDiff_mul_right (I := I) (n := n)).continuous⟩

@[simp]
theorem leftTranslationSection_apply_apply (x₀ z x : G) :
    leftTranslationSection I n x₀ z x = z * x₀⁻¹ * x :=
  Diffeomorph.smulContinuousMonoidHom_apply_apply (I := I) (I' := I) (n := n) (z * x₀⁻¹) x

/-- The left-translation section of evaluation at `x₀` takes `x₀` to the prescribed point. -/
theorem leftTranslationSection_apply_self (x₀ z : G) : leftTranslationSection I n x₀ z x₀ = z := by
  simp

/-- The left-translation section of evaluation at `x₀` passes through the identity at `x₀`. -/
@[simp]
theorem leftTranslationSection_self (x₀ : G) : leftTranslationSection I n x₀ x₀ = 1 :=
  Diffeomorph.ext fun x ↦ by simp

variable [T2Space G] [LocallyCompactSpace E]

variable (I n) in
/-- **Evaluation on the diffeomorphism group of a compact Lie group is a trivial bundle.** For a
compact Hausdorff `C^n` Lie group `G` with locally compact model space and a point `x₀ : G`, the map
`g ↦ (g x₀, L_{g(x₀) x₀⁻¹}⁻¹ * g)` is a homeomorphism from `Diff(G)`, with the weak Whitney
topology, onto `G × Diff(G, x₀)`, with `Diff(G, x₀)` the stabilizer of `x₀`. Its first coordinate
is evaluation at `x₀`, and its inverse sends `(z, h)` to `L_{z x₀⁻¹} * h`
(`TauCeti.Lie.diffeomorphHomeomorphProdStabilizer_symm_apply`). -/
def diffeomorphHomeomorphProdStabilizer (x₀ : G) :
    (G ≃ₘ^n⟮I, I⟯ G) ≃ₜ G × stabilizer (G ≃ₘ^n⟮I, I⟯ G) x₀ :=
  orbitMapHomeomorph x₀ (Diffeomorph.continuous_eval_const x₀) (leftTranslationSection I n x₀)
    (map_continuous _) (leftTranslationSection_apply_self x₀)

@[simp]
theorem diffeomorphHomeomorphProdStabilizer_apply_fst (x₀ : G) (g : G ≃ₘ^n⟮I, I⟯ G) :
    (diffeomorphHomeomorphProdStabilizer I n x₀ g).1 = g x₀ :=
  orbitMapHomeomorph_apply_fst g

@[simp]
theorem coe_diffeomorphHomeomorphProdStabilizer_apply_snd (x₀ : G) (g : G ≃ₘ^n⟮I, I⟯ G) :
    ((diffeomorphHomeomorphProdStabilizer I n x₀ g).2 : G ≃ₘ^n⟮I, I⟯ G) =
      (leftTranslationSection I n x₀ (g x₀))⁻¹ * g :=
  coe_orbitMapHomeomorph_apply_snd g

@[simp]
theorem diffeomorphHomeomorphProdStabilizer_symm_apply (x₀ : G)
    (p : G × stabilizer (G ≃ₘ^n⟮I, I⟯ G) x₀) :
    (diffeomorphHomeomorphProdStabilizer I n x₀).symm p = leftTranslationSection I n x₀ p.1 * p.2 :=
  orbitMapHomeomorph_symm_apply p

end TauCeti.Lie
