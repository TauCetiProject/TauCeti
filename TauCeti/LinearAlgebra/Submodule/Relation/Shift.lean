/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Map
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Cyclic shifts of linear relations

Cut a periodic word into two pieces, acting by relations A from M to N and B from N to M.
Moving the cut past A exchanges the composites AB and BA (written in traversal order).
The relation A gives a canonical linear equivalence of their regular quotients. Moving
the cut past B as well acts by the original monodromy.

The argument applies to arbitrary modules. The rolling rules for least and greatest
fixed points transport the two chain spaces. On bi-infinite chains a single step
then preserves and reflects membership in the denominator of the regular quotient.

See W. Crawley-Boevey, *Classification of modules for infinite-dimensional string
algebras*, §§4, 6–7. The projection argument follows `Submodule.relRegularEquiv`.
-/

public section

namespace Submodule

section Chains

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] (A : Submodule R (M × N)) (B : Submodule R (N × M))

/-- The order homomorphism of a composite acts in traversal order. -/
theorem relImageHom_relComp :
    (A.relComp B).relImageHom = B.relImageHom.comp A.relImageHom := by
  apply OrderHom.ext
  funext U
  -- OrderHom.comp evaluates by definition. Expose both applications for relImageHom_apply.
  change _ = B.relImageHom (A.relImageHom U)
  simp only [relImageHom_apply, relImage_relComp]

/-- Moving a cut past A transports the submodule reachable from zero. -/
theorem relImage_relFiniteChain_relComp :
    A.relImage (A.relComp B).relFiniteChain = (B.relComp A).relFiniteChain := by
  rw [relFiniteChain_eq_lfp, relFiniteChain_eq_lfp, relImageHom_relComp,
    relImageHom_relComp, ← relImageHom_apply, OrderHom.map_lfp_comp]

/-- Moving a cut past A transports the submodule admitting infinite backward chains. -/
theorem relImage_relInfiniteChain_relComp :
    A.relImage (A.relComp B).relInfiniteChain = (B.relComp A).relInfiniteChain := by
  rw [relInfiniteChain_eq_gfp, relInfiniteChain_eq_gfp, relImageHom_relComp,
    relImageHom_relComp, ← relImageHom_apply, OrderHom.map_gfp_comp]

/-- The middle point of a composite step on a bi-infinite chain belongs to the
bi-infinite chain space of the shifted composite. -/
theorem mem_relSharp_relComp_of_steps {x z : M} {y : N}
    (hx : x ∈ (A.relComp B).relInfiniteChain) (hz : z ∈ (A.relComp B).relInv.relInfiniteChain)
    (hxy : (x, y) ∈ A) (hyz : (y, z) ∈ B) : y ∈ (B.relComp A).relSharp := by
  rw [mem_relSharp, relInv_relComp, ← relImage_relInfiniteChain_relComp,
    ← B.relInv.relImage_relInfiniteChain_relComp]
  rw [relInv_relComp] at hz
  exact ⟨mem_relImage.mpr ⟨x, hx, hxy⟩, mem_relImage.mpr ⟨z, hz, mem_relInv.mpr hyz⟩⟩

/-- Every bi-infinite chain point has a successor across the cut. -/
theorem exists_relSharp_shift {x : M} (hx : x ∈ (A.relComp B).relSharp) :
    ∃ y ∈ (B.relComp A).relSharp, (x, y) ∈ A := by
  obtain ⟨z, hz, h⟩ := (A.relComp B).exists_relSharp_succ hx
  obtain ⟨y, hxy, hyz⟩ := mem_relComp.mp h
  exact ⟨y, A.mem_relSharp_relComp_of_steps B ((mem_relSharp _).mp hx).1
    ((mem_relSharp _).mp hz).2 hxy hyz, hxy⟩

/-- Every bi-infinite chain point has a predecessor across the cut. -/
theorem exists_relSharp_shift_pred {y : N} (hy : y ∈ (B.relComp A).relSharp) :
    ∃ x ∈ (A.relComp B).relSharp, (x, y) ∈ A := by
  obtain ⟨z, hz, h⟩ := (B.relComp A).exists_relSharp_pred hy
  obtain ⟨x, hzx, hxy⟩ := mem_relComp.mp h
  exact ⟨x, B.mem_relSharp_relComp_of_steps A ((mem_relSharp _).mp hz).1
    ((mem_relSharp _).mp hy).2 hzx hxy, hxy⟩

end Chains

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (A : Submodule R (M × N)) (B : Submodule R (N × M))

/-- A step across the cut preserves the denominator if its output has an infinite
forward chain. -/
theorem mem_relFlat_of_shift {x : M} {y : N} (hx : x ∈ (A.relComp B).relFlat)
    (hy : y ∈ (B.relComp A).relInv.relInfiniteChain) (h : (x, y) ∈ A) :
    y ∈ (B.relComp A).relFlat := by
  obtain ⟨a, ha, b, hb, rfl⟩ := (A.relComp B).mem_relFlat.mp hx
  obtain ⟨ha₁, ha₂⟩ := mem_inf.mp ha
  rw [relInv_relComp, ← A.relInv.relImage_relFiniteChain_relComp] at ha₂
  obtain ⟨u, hu, hau⟩ := mem_relImage.mp ha₂
  have hau' : (a, u) ∈ A := mem_relInv.mp hau
  have hby : (b, y - u) ∈ A := by simpa using A.sub_mem h hau'
  rw [← relInv_relComp] at hu
  refine (B.relComp A).mem_relFlat.mpr ⟨u, mem_inf.mpr ⟨?_, hu⟩, y - u,
    mem_inf.mpr ⟨?_, (B.relComp A).relInv.relInfiniteChain.sub_mem hy
      ((B.relComp A).relInv.relFiniteChain_le_relInfiniteChain hu)⟩, add_sub_cancel _ _⟩
  · rw [← relImage_relInfiniteChain_relComp]
    exact mem_relImage.mpr ⟨a, ha₁, hau'⟩
  · rw [← relImage_relFiniteChain_relComp]
    exact mem_relImage.mpr ⟨b, (mem_inf.mp hb).1, hby⟩

/-- On bi-infinite chains, a step across the cut detects the denominator in both directions. -/
theorem mem_relFlat_iff_of_shift {x : M} {y : N} (hx : x ∈ (A.relComp B).relInfiniteChain)
    (hy : y ∈ (B.relComp A).relInv.relInfiniteChain) (h : (x, y) ∈ A) :
    x ∈ (A.relComp B).relFlat ↔ y ∈ (B.relComp A).relFlat := by
  refine ⟨fun hx' ↦ A.mem_relFlat_of_shift B hx' hy h, fun hy' ↦ ?_⟩
  simpa only [← relInv_relComp, relFlat_relInv] using
    A.relInv.mem_relFlat_of_shift B.relInv (y := x) (x := y)
      (by rwa [← relInv_relComp, relFlat_relInv])
      (by rwa [← relInv_relComp, relInv_relInv]) (mem_relInv.mpr h)

/-- The relation between the two regular quotients induced by A is the graph of
a linear equivalence. We use both projections of the relation on chain spaces,
so no linear choice of intermediate representatives is needed. -/
private theorem exists_shift_equiv :
    ∃ e : (A.relComp B).RelRegular ≃ₗ[R] (B.relComp A).RelRegular,
      ∀ (x : (A.relComp B).relSharp) (y : (B.relComp A).relSharp),
        (x.val, y.val) ∈ A → e (Quotient.mk x) = Quotient.mk y := by
  let C := A.relComp B
  let D := B.relComp A
  let L := A.comap (C.relSharp.subtype.prodMap D.relSharp.subtype)
  have hL (x : C.relSharp) (y : D.relSharp) : (x, y) ∈ L ↔ (x.val, y.val) ∈ A := by
    simp only [L, mem_comap, LinearMap.prodMap_apply, subtype_apply]
  let p : L →ₗ[R] C.RelRegular := (C.relFlat.submoduleOf C.relSharp).mkQ.comp
    ((LinearMap.fst R _ _).comp L.subtype)
  let q : L →ₗ[R] D.RelRegular := (D.relFlat.submoduleOf D.relSharp).mkQ.comp
    ((LinearMap.snd R _ _).comp L.subtype)
  have hp : Function.Surjective p := by
    intro z
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
    obtain ⟨y, hy, h⟩ := A.exists_relSharp_shift B x.property
    exact ⟨⟨(x, ⟨y, hy⟩), (hL _ _).mpr h⟩, rfl⟩
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ z
    obtain ⟨x, hx, h⟩ := A.exists_relSharp_shift_pred B y.property
    exact ⟨⟨(⟨x, hx⟩, y), (hL _ _).mpr h⟩, rfl⟩
  have hk : p.ker = q.ker := by
    ext z
    simp only [p, q, LinearMap.mem_ker, LinearMap.comp_apply, subtype_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, mkQ_apply, Quotient.mk_eq_zero, mem_submoduleOf]
    exact A.mem_relFlat_iff_of_shift B (C.mem_relSharp.mp z.val.1.property).1
      (D.mem_relSharp.mp z.val.2.property).2 ((hL _ _).mp z.property)
  refine ⟨p.equivOfSurjectiveOfKerEq q hp hq hk, fun x y h ↦ ?_⟩
  exact LinearMap.equivOfSurjectiveOfKerEq_apply p q hp hq hk ⟨(x, y), (hL _ _).mpr h⟩

/-- Shift the cut past A by sending a chain point to its next point modulo the
denominator. The reverse equivalence traverses A backwards. -/
noncomputable def relRegularShift :
    (A.relComp B).RelRegular ≃ₗ[R] (B.relComp A).RelRegular :=
  (A.exists_shift_equiv B).choose

/-- Any step in A between bi-infinite chain points computes the shift. -/
@[grind →]
theorem relRegularShift_apply_mk {x : (A.relComp B).relSharp} {y : (B.relComp A).relSharp}
    (h : (x.val, y.val) ∈ A) :
    A.relRegularShift B (Quotient.mk x) = Quotient.mk y :=
  (A.exists_shift_equiv B).choose_spec x y h

/-- A backward step in A computes the inverse shift. -/
@[grind →]
theorem relRegularShift_symm_apply_mk {x : (A.relComp B).relSharp} {y : (B.relComp A).relSharp}
    (h : (x.val, y.val) ∈ A) :
    (A.relRegularShift B).symm (Quotient.mk y) = Quotient.mk x :=
  (A.relRegularShift B).symm_apply_eq.mpr (A.relRegularShift_apply_mk B h).symm

/-- The action on steps between bi-infinite chain points determines the shift. -/
theorem relRegularShift_unique
    (e : (A.relComp B).RelRegular ≃ₗ[R] (B.relComp A).RelRegular)
    (h : ∀ (x : (A.relComp B).relSharp) (y : (B.relComp A).relSharp),
      (x.val, y.val) ∈ A → e (Quotient.mk x) = Quotient.mk y) :
    e = A.relRegularShift B := by
  ext z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨y, hy, hxy⟩ := A.exists_relSharp_shift B x.property
  exact (h x ⟨y, hy⟩ hxy).trans (A.relRegularShift_apply_mk B (y := ⟨y, hy⟩) hxy).symm

/-- Traversing both pieces of the period acts by the regular automorphism. -/
@[simp]
theorem relRegularShift_relRegularShift (z : (A.relComp B).RelRegular) :
    B.relRegularShift A (A.relRegularShift B z) = (A.relComp B).relRegularEquiv z := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨y, hy, hxy⟩ := A.exists_relSharp_shift B x.property
  obtain ⟨w, hw, hyw⟩ := B.exists_relSharp_shift A hy
  rw [A.relRegularShift_apply_mk B (y := ⟨y, hy⟩) hxy,
    B.relRegularShift_apply_mk A (y := ⟨w, hw⟩) hyw]
  exact ((A.relComp B).relRegularEquiv_apply_mk (mem_relComp.mpr ⟨y, hxy, hyw⟩)).symm

/-- Cyclically shifting the period intertwines the monodromies. -/
theorem relRegularShift_relRegularEquiv (z : (A.relComp B).RelRegular) :
    A.relRegularShift B ((A.relComp B).relRegularEquiv z) =
      (B.relComp A).relRegularEquiv (A.relRegularShift B z) := by
  rw [← A.relRegularShift_relRegularShift B, B.relRegularShift_relRegularShift A]

/-- A pair of maps preserving the two pieces gives a commuting square of shifts. -/
theorem relRegularShift_relRegularMap {M' N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] {A' : Submodule R (M' × N')} {B' : Submodule R (N' × M')}
    {f : M →ₗ[R] M'} {g : N →ₗ[R] N'} (hA : A.RelMapsTo A' f g) (hB : B.RelMapsTo B' g f)
    (z : (A.relComp B).RelRegular) :
    A'.relRegularShift B' ((A.relComp B).relRegularMap (A'.relComp B') f (hA.relComp hB) z) =
      (B.relComp A).relRegularMap (B'.relComp A') g (hB.relComp hA) (A.relRegularShift B z) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨y, hy, hxy⟩ := A.exists_relSharp_shift B x.property
  rw [A.relRegularShift_apply_mk B (y := ⟨y, hy⟩) hxy, relRegularMap_apply_mk,
    relRegularMap_apply_mk]
  exact A'.relRegularShift_apply_mk B' (relMapsTo_iff.mp hA hxy)

/-- Transport regular quotients along equality of relations, for example when
reassociating a composite. Representatives keep the same ambient value. -/
def relRegularCongr {C D : Submodule R (M × M)} (h : C = D) :
    C.RelRegular ≃ₗ[R] D.RelRegular :=
  h ▸ LinearEquiv.refl R C.RelRegular

/-- Transport does not change the ambient representative. -/
@[simp]
theorem relRegularCongr_apply_mk {C D : Submodule R (M × M)} (h : C = D) (x : C.relSharp) :
    relRegularCongr h (Quotient.mk x) =
      Quotient.mk (⟨x.val, h ▸ x.property⟩ : D.relSharp) := by
  subst D
  rfl

/-- Transport along reflexivity is the identity. -/
@[simp]
theorem relRegularCongr_refl (C : Submodule R (M × M)) :
    relRegularCongr (rfl : C = C) = LinearEquiv.refl R C.RelRegular := by
  rfl

/-- Reversing the equality reverses the transport. -/
@[simp]
theorem relRegularCongr_symm {C D : Submodule R (M × M)} (h : C = D) :
    (relRegularCongr h).symm = relRegularCongr h.symm := by
  subst D
  rfl

/-- Moving a cut across two consecutive pieces agrees with moving it across
their composite. The three transports only reassociate the period. -/
theorem relRegularShift_relComp {P : Type*} [AddCommGroup P] [Module R P]
    (F : Submodule R (M × N)) (G : Submodule R (N × P)) (H : Submodule R (P × M))
    (z : ((F.relComp G).relComp H).RelRegular) :
    (F.relComp G).relRegularShift H z =
      relRegularCongr (H.relComp_assoc F G)
        (G.relRegularShift (H.relComp F)
          (relRegularCongr (G.relComp_assoc H F)
            (F.relRegularShift (G.relComp H) (relRegularCongr (F.relComp_assoc G H) z)))) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  have hx : x.val ∈ (F.relComp (G.relComp H)).relSharp := by
    rw [← relComp_assoc]
    exact x.property
  obtain ⟨y, hy, hxy⟩ := F.exists_relSharp_shift (G.relComp H) hx
  rw [relComp_assoc] at hy
  obtain ⟨w, hw, hyw⟩ := G.exists_relSharp_shift (H.relComp F) hy
  rw [← relComp_assoc] at hy
  rw [relRegularCongr_apply_mk, F.relRegularShift_apply_mk _ (y := ⟨y, hy⟩) hxy,
    relRegularCongr_apply_mk, G.relRegularShift_apply_mk _ (y := ⟨w, hw⟩) hyw,
    relRegularCongr_apply_mk]
  exact relRegularShift_apply_mk _ _ (mem_relComp.mpr ⟨y, hxy, hyw⟩)

/-- Reversing the period changes a shift across A into the inverse shift.
The transports identify inverse composites with composites in reverse order. -/
theorem relRegularShift_relInv (z : (B.relComp A).RelRegular) :
    A.relInv.relRegularShift B.relInv
        (relRegularCongr (B.relInv_relComp A) ((B.relComp A).relInvRegularEquiv.symm z)) =
      relRegularCongr (A.relInv_relComp B)
        ((A.relComp B).relInvRegularEquiv.symm ((A.relRegularShift B).symm z)) := by
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨x, hx, hxy⟩ := A.exists_relSharp_shift_pred B y.property
  rw [A.relRegularShift_symm_apply_mk B (x := ⟨x, hx⟩) hxy,
    relInvRegularEquiv_symm_apply_mk, relInvRegularEquiv_symm_apply_mk,
    relRegularCongr_apply_mk, relRegularCongr_apply_mk]
  exact relRegularShift_apply_mk _ _ (mem_relInv.mpr hxy)

end Submodule
