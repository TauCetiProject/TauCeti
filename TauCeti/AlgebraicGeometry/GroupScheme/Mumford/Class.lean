/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Over
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Kernel
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

/-!
# The Mumford correspondence on line-bundle classes

On a monoid scheme `G` over `S`, the normalized Mumford construction is a homomorphism from
`Pic(G)` to `Pic(G ×ₛ G)`. It kills classes pulled back from `S`, commutes with pullback along
homomorphisms, also along those lying over a change of base such as the passage to a fibre, so
isomorphisms of monoid schemes preserve its triviality, and it is invariant under interchange of
the factors when `G` is commutative. For a class with trivial cube class it is also invariant
under left multiplication by an `S`-point (`mumfordClass_pullback_mulLeft_of_cubeClass_eq_one`).
Along `a × id : T ×ₛ G ⟶ G ×ₛ G` it pulls back to the pairing of the `T`-point `a` with the second
projection (`pullback_whiskerRight_mumfordClass`).

On a group scheme, the kernel `K(c)` of the pairing of a class `c`
(`TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernel`) consists of the `T`-points `a` along
which `a × id : T ×ₛ G ⟶ G ×ₛ G` pulls the Mumford class of `c` back to the trivial class. Hence
`K(c)` is everything exactly when the Mumford class of `c` is trivial, and pulling `c` back along a
homomorphism `f` enlarges its kernel to contain `f⁻¹ K(c)`.

## References

* D. Mumford, *Abelian Varieties*, §6, Corollary 4.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry
open LineBundleClass

universe u

variable {S : Scheme.{u}}

/-- The normalized Mumford correspondence, as a homomorphism of Picard groups. Its four
factors are the pullback along multiplication, the inverses of the two projection pullbacks,
and the pullback along the constant map at the identity. -/
noncomputable def mumfordClass (G : Over S) [MonObj G] :
    LineBundleClass G.left →* LineBundleClass (Limits.pullback G.hom G.hom) :=
  pairingClassHom (fst G G) (snd G G)

/-- The normalized Mumford class is the pairing of the two projections of `G ×ₛ G`. -/
theorem mumfordClass_eq_pairing (G : Over S) [MonObj G] (L : LineBundleClass G.left) :
    mumfordClass G L = pairing L (fst G G) (snd G G) :=
  pairingClassHom_apply L (fst G G) (snd G G)

/-- The four factors of the normalized Mumford correspondence on a line-bundle class. -/
theorem mumfordClass_apply (G : Over S) [MonObj G] (L : LineBundleClass G.left) :
    mumfordClass G L = pullback μ[G].left L /
      (pullback (fst G G).left L * pullback (snd G G).left L) *
        pullback (toUnit (G ⊗ G) ≫ η[G]).left L := by
  have hmul : fst G G * snd G G = μ[G] := by
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  simp only [mumfordClass_eq_pairing, pairing_def, hmul, Hom.one_def, div_eq_mul_inv,
    mul_inv, mul_assoc]

/-- The Mumford class of `c` pulls back along `a × id : T ×ₛ G ⟶ G ×ₛ G` to the pairing of `c`
with `a` and the second projection of `T ×ₛ G`. -/
theorem pullback_whiskerRight_mumfordClass (G : Over S) [MonObj G] (c : LineBundleClass G.left)
    {T : Over S} (a : T ⟶ G) :
    pullback (a ▷ G).left (mumfordClass G c) = pairing c (fst T G ≫ a) (snd T G) := by
  rw [mumfordClass_eq_pairing, pullback_pairing, whiskerRight_fst, whiskerRight_snd]

/-- The Mumford class restricts to the trivial class along `x ↦ (x, 1)`. -/
-- Rewrite before `Over.lift_left` expands the slice lift.
@[simp↓]
theorem pullback_lift_id_unit_mumfordClass (G : Over S) [MonObj G] (L : LineBundleClass G.left) :
    pullback (lift (𝟙 G) (toUnit G ≫ η[G])).left (mumfordClass G L) = 1 := by
  rw [mumfordClass_eq_pairing, pullback_pairing, lift_fst, lift_snd, ← Hom.one_def]
  exact pairing_one_right L _

/-- The Mumford class restricts to the trivial class along `x ↦ (1, x)`. -/
-- Rewrite before `Over.lift_left` expands the slice lift.
@[simp↓]
theorem pullback_lift_unit_id_mumfordClass (G : Over S) [MonObj G] (L : LineBundleClass G.left) :
    pullback (lift (toUnit G ≫ η[G]) (𝟙 G)).left (mumfordClass G L) = 1 := by
  rw [mumfordClass_eq_pairing, pullback_pairing, lift_fst, lift_snd, ← Hom.one_def]
  exact pairing_one_left L _

/-- On a commutative monoid scheme, swapping the two factors preserves the Mumford class. -/
@[simp]
theorem pullback_pullbackSymmetry_hom_mumfordClass (G : Over S) [MonObj G] [IsCommMonObj G]
    (L : LineBundleClass G.left) :
    pullback (Limits.pullbackSymmetry G.hom G.hom).hom (mumfordClass G L) =
      mumfordClass G L := by
  rw [← Over.braiding_hom_left (R := G) (S := G)]
  simp only [mumfordClass_apply, div_eq_mul_inv, pullback_mul, pullback_inv, pullback_comp,
    ← Over.comp_left, IsCommMonObj.mul_comm, braiding_hom_fst, braiding_hom_snd, comp_toUnit_assoc,
    mul_comm (pullback (fst G G).left L) (pullback (snd G G).left L)]

/-- The Mumford correspondence commutes with pullback along a morphism of monoid schemes lying
over a morphism of bases: a scheme morphism `ψ : H ⟶ G` over `b : S' ⟶ S` compatible with the
units and the multiplications. Base changes and fibres of a monoid scheme are the main examples. -/
theorem pullback_map_mumfordClass {S' : Scheme.{u}} {G : Over S} {H : Over S'} [MonObj G]
    [MonObj H] (b : S' ⟶ S) (ψ : H.left ⟶ G.left) (hψ : H.hom ≫ b = ψ ≫ G.hom)
    (hone : η[H].left ≫ ψ = b ≫ η[G].left)
    (hmul : μ[H].left ≫ ψ =
      Limits.pullback.map H.hom H.hom G.hom G.hom ψ ψ b hψ hψ ≫ μ[G].left)
    (L : LineBundleClass G.left) :
    pullback (Limits.pullback.map H.hom H.hom G.hom G.hom ψ ψ b hψ hψ) (mumfordClass G L) =
      mumfordClass H (pullback ψ L) := by
  have hfst : Limits.pullback.map H.hom H.hom G.hom G.hom ψ ψ b hψ hψ ≫ (fst G G).left =
      (fst H H).left ≫ ψ := by simp
  have hsnd : Limits.pullback.map H.hom H.hom G.hom G.hom ψ ψ b hψ hψ ≫ (snd G G).left =
      (snd H H).left ≫ ψ := by simp
  have hunit : Limits.pullback.map H.hom H.hom G.hom G.hom ψ ψ b hψ hψ ≫
      (toUnit (G ⊗ G) ≫ η[G]).left = (toUnit (H ⊗ H) ≫ η[H]).left ≫ ψ := by
    simp [hone, reassoc_of% hψ]
  simp only [mumfordClass_apply, div_eq_mul_inv, pullback_mul, pullback_inv, pullback_comp,
    hfst, hsnd, hunit, ← hmul]

/-- The Mumford correspondence commutes with pullback along a homomorphism of monoid schemes. -/
@[simp]
theorem pullback_mumfordClass {G H : Over S} [MonObj G] [MonObj H] (f : G ⟶ H)
    [IsMonHom f] (L : LineBundleClass H.left) :
    pullback (X := Limits.pullback G.hom G.hom) (Y := Limits.pullback H.hom H.hom)
      (f ⊗ₘ f).left (mumfordClass H L) = mumfordClass G (pullback f.left L) := by
  rw [Over.tensorHom_left]
  exact pullback_map_mumfordClass (𝟙 S) f.left (by simp)
    (by rw [Category.id_comp, ← Over.comp_left, IsMonHom.one_hom])
    (by rw [← Over.comp_left, IsMonHom.mul_hom, Over.comp_left, Over.tensorHom_left]) L

/-- Pullback along an isomorphism of monoid schemes over `S`, given as a scheme isomorphism
`ψ : H ⟶ G` over `S` compatible with the units and the multiplications, preserves and reflects
triviality of the Mumford class. -/
theorem mumfordClass_pullback_eq_one_iff_of_isIso {G H : Over S} [MonObj G] [MonObj H]
    (ψ : H.left ⟶ G.left) [IsIso ψ] (hψ : H.hom ≫ 𝟙 S = ψ ≫ G.hom)
    (hone : η[H].left ≫ ψ = 𝟙 S ≫ η[G].left)
    (hmul : μ[H].left ≫ ψ =
      Limits.pullback.map H.hom H.hom G.hom G.hom ψ ψ (𝟙 S) hψ hψ ≫ μ[G].left)
    (L : LineBundleClass G.left) :
    mumfordClass H (pullback ψ L) = 1 ↔ mumfordClass G L = 1 := by
  have h := (pullbackEquiv (asIso (Limits.pullback.map H.hom H.hom G.hom G.hom ψ ψ (𝟙 S) hψ
    hψ))).map_eq_one_iff (x := mumfordClass G L)
  rwa [pullbackEquiv_apply, asIso_hom, pullback_map_mumfordClass (𝟙 S) ψ hψ hone hmul L] at h

/-- A line-bundle class pulled back from the base has trivial Mumford correspondence. -/
@[simp]
theorem mumfordClass_pullback_hom (G : Over S) [MonObj G] (L : LineBundleClass S) :
    mumfordClass G (pullback G.hom L) = 1 := by
  rw [mumfordClass_eq_pairing, pairing_pullback_hom]

/-- **Translation invariance of the Mumford class.** For a class `c` with trivial cube class and
an `S`-point `a` of `G`, the left translate `t_a^*c`, the pullback of `c` along left multiplication
`t_a = TauCeti.MonObj.mulLeft a : x ↦ a x`, has the same Mumford class as `c`. -/
@[simp]
theorem mumfordClass_pullback_mulLeft_of_cubeClass_eq_one (G : Over S) [MonObj G]
    {c : LineBundleClass G.left} (h : cubeClass c = 1) (a : 𝟙_ (Over S) ⟶ G) :
    mumfordClass G (pullback (MonObj.mulLeft a).left c) = mumfordClass G c := by
  rw [mumfordClass_eq_pairing, mumfordClass_eq_pairing,
    pairing_pullback_mulLeft_of_cubeClass_eq_one h]

section Group

variable {G : Over S} [GrpObj G]

/-- A `T`-point `a` is in the kernel of the pairing of `c` exactly when the Mumford class of `c`
pulls back to the trivial class along `a × id : T ×ₛ G ⟶ G ×ₛ G`. -/
theorem mem_pairingKernel_iff_pullback_mumfordClass {c : LineBundleClass G.left} {T : Over S}
    {a : T ⟶ G} : a ∈ pairingKernel c T ↔ pullback (a ▷ G).left (mumfordClass G c) = 1 := by
  rw [mem_pairingKernel_iff, pullback_whiskerRight_mumfordClass]

/-- Every point is in the kernel of the pairing of `c`, over every test object, exactly when the
Mumford class of `c` is trivial. -/
theorem forall_pairingKernel_eq_top_iff {c : LineBundleClass G.left} :
    (∀ T : Over S, pairingKernel c T = ⊤) ↔ mumfordClass G c = 1 := by
  refine ⟨fun h ↦ ?_, fun h T ↦ ?_⟩
  · have hid := (h G).ge (Subgroup.mem_top (𝟙 G))
    rwa [mem_pairingKernel_iff_pullback_mumfordClass, id_whiskerRight, Over.id_left,
      pullback_id] at hid
  · ext a
    simp only [mem_pairingKernel_iff_pullback_mumfordClass, h, pullback_one, Subgroup.mem_top]

/-- Pulling a class back along a homomorphism `f : G ⟶ H` of group schemes enlarges its kernel:
`f⁻¹ K(c) ⊆ K(f^*c)`. -/
theorem comap_pairingKernel_le_pairingKernel_pullback {H : Over S} [GrpObj H] (f : G ⟶ H)
    [IsMonHom f] (c : LineBundleClass H.left) (T : Over S) :
    (pairingKernel c T).comap (IsMonHom.monoidHom f T) ≤ pairingKernel (pullback f.left c) T := by
  intro a ha
  rw [Subgroup.mem_comap, IsMonHom.monoidHom_apply,
    mem_pairingKernel_iff_pullback_mumfordClass] at ha
  have h : (a ▷ G) ≫ (f ⊗ₘ f) = (T ◁ f) ≫ (a ≫ f) ▷ H := by
    rw [whiskerRight_comp_tensorHom, tensorHom_def']
  rw [mem_pairingKernel_iff_pullback_mumfordClass, ← pullback_mumfordClass, pullback_comp,
    ← Over.comp_left, h, Over.comp_left, ← pullback_comp, ha, pullback_one]

end Group

end TauCeti.GroupScheme
